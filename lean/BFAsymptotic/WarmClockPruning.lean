import BFAsymptotic.WarmClockDemandCharge
import BFAsymptotic.WarmDisjointComparisons

namespace BFAsymptotic.WarmClock
open BFShared WarmLogged WarmSlots
open scoped Classical

variable {A : Type*}

/-- The pre-pruning graph: every ordinary L releases a virtual bare-L
slot, and each actual SS birth releases its physical pair slot. -/
noncomputable def fullPool (I : Input A) : Finset (Clock I) :=
  Finset.univ.filter fun u => LargeRelease I u ∨ PairBirth I u

noncomputable def fullSlots (I : Input A) (u : Clock I) : Slot :=
  match I.action u with
  | .regular a => if 1/2 < I.size a then ⟨u.val,1-I.size a⟩ else I.roomAtBirth u
  | _ => I.roomAtBirth u

private theorem poolBefore_subset_fullPool (I : Input A) (t : ℕ) : poolBefore I t ⊆ fullPool I := by
  intro b hb
  rcases ((mem_poolBefore t b).mp hb).1.1 with h | h
  · obtain ⟨a,ha,hs,_⟩ := h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl ⟨a,ha,hs⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr h⟩

private theorem room_agrees_on_retained {I : Input A} {b : Clock I} {t : ℕ} (h : b ∈ poolBefore I t) :
    fullSlots I b = I.roomAtBirth b := by
  rcases ((mem_poolBefore t b).mp h).1.1 with h | h
  · obtain ⟨a,ha,hsize,hd⟩ := h
    have ht : target (loads (I.frame b.val)) (I.size a) = none := by
      cases ht : target (loads (I.frame b.val)) (I.size a) with
      | none => rfl
      | some i =>
        have hi : i.val < (I.frame b.val).length := by simpa [loads] using i.isLt
        simp only [Input.dest,land,ha,ht,Option.map_some,Option.getD_some,Option.some.injEq] at hd
        omega
    have hr : fullSlots I b = ⟨b.val,1-I.size a⟩ := by simp only [fullSlots,ha,if_pos hsize]
    rw [hr]
    unfold Input.roomAtBirth
    simp [hd,Input.frame,ha,replay,ht,openBin]
  · obtain ⟨a,_,_,ha,_,_,_⟩ := h
    simp only [fullSlots,ha.1,if_neg (not_lt_of_ge ha.2)]

/-- The vertices to remove are determined by the final first-touch test. -/
noncomputable def deletedSlots (I : Input A) : List (Clock I) :=
  (fullPool I \ poolBefore I 0).toList

private theorem mem_fold_erase {ι : Type*} [DecidableEq ι] (pool : Finset ι) (l : List ι) (a : ι) :
    a ∈ l.foldl Finset.erase pool ↔ a ∈ pool ∧ a ∉ l := by
  induction l generalizing pool with
  | nil => simp
  | cons b bs ih => simp only [List.foldl_cons,ih,Finset.mem_erase,List.mem_cons,not_or]; tauto

theorem erase_deletedSlots (I : Input A) : (deletedSlots I).foldl Finset.erase (fullPool I) = poolBefore I 0 := by
  ext a
  rw [mem_fold_erase]
  have hsub (h : a ∈ poolBefore I 0) := poolBefore_subset_fullPool I 0 h
  simp only [deletedSlots,Finset.mem_toList,Finset.mem_sdiff]
  tauto

private theorem schedule_transport {ι : Type*} [DecidableEq ι] {s t : ι → Slot} {pool : Finset ι} {qs n}
    (h : Schedule s pool qs n) (he : ∀ a ∈ pool, s a = t a) : Schedule t pool qs n := by
  induction h with
  | nil => exact .nil _
  | skip _ ih => exact .skip (ih he)
  | take a ha hf _ ih =>
    refine .take a ha ?_ (ih (fun b hb => he b (Finset.mem_of_mem_erase hb)))
    unfold Fits at hf ⊢
    rwa [← he a ha]

/-- Requests before demand deletion, in original clock order. -/
noncomputable def allRequests (I : Input A) (t : ℕ) : ℕ → List Request
  | 0 => []
  | n+1 => if ht : t < I.n then
      if smallVisit I ⟨t,ht⟩ then request I ⟨t,ht⟩ :: allRequests I (t+1) n else allRequests I (t+1) n
    else []

noncomputable def keepRequest (I : Input A) (p : Request) : Bool :=
  decide (∃ u : Clock I, u.val = p.time ∧ KeepEvent I u)

private theorem keepReq_spec (I : Input A) (u : Clock I) : keepRequest I (request I u) = true ↔ KeepEvent I u := by
  simp only [keepRequest,decide_eq_true_eq,request]
  constructor
  · rintro ⟨v,hv,h⟩
    have he : v = u := Fin.ext hv
    exact he ▸ h
  · exact fun h => ⟨u,rfl,h⟩

private theorem keep_is_small {I : Input A} {t : Clock I} (h : KeepEvent I t) : smallVisit I t := by
  rcases h with ⟨b,hb⟩ | (⟨a,ha⟩ | ⟨a,j,z,ha,_⟩)
  · exact hb.2.2
  · exact ⟨a,ha.1⟩
  · exact ⟨a,ha⟩

theorem filter_actual_requests (I : Input A) (t n : ℕ) :
    (allRequests I t n).filter (keepRequest I) = transcript I t n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    by_cases h : t < I.n
    · by_cases hk : KeepEvent I ⟨t,h⟩
      · have hs := keep_is_small hk
        have he := (keepReq_spec I ⟨t,h⟩).mpr hk
        simp only [allRequests,transcript,dif_pos h,if_pos hs,if_pos hk,List.filter_cons,he,if_true,ih]
      · have he : keepRequest I (request I ⟨t,h⟩) = false :=
          Bool.eq_false_iff.mpr (fun hh => hk ((keepReq_spec I ⟨t,h⟩).mp hh))
        by_cases hs : smallVisit I ⟨t,h⟩
        · simp [allRequests,transcript,h,hs,hk,he,ih]
        · simp [allRequests,transcript,h,hs,hk,ih]
    · simp [allRequests,transcript,h]

/-- Canonical release and demand deletion of the actual clock graph.
There is no caller-supplied retained schedule or pruning identity. -/
theorem full_comparison_card_bound (I : Input A) (hl : I.Legal) (m : ℕ)
    (h : Schedule (fullSlots I) (fullPool I) (allRequests I 0 I.n) m) :
    m ≤ (serviceTimes I).card+(deletedSlots I).length+
      ((allRequests I 0 I.n).filter (fun p => !keepRequest I p)).length := by
  obtain ⟨k,hk,hs⟩ := count_after_deletions h (deletedSlots I) (keepRequest I)
  rw [erase_deletedSlots,filter_actual_requests] at hs
  have hs' := schedule_transport hs (fun _ hb => room_agrees_on_retained hb)
  have hkle := tight_optimal (physical_tight (counted_retained_schedule I hl)) (transcript_order I 0 I.n) hs'
  omega

private def DroppedAt (I : Input A) (t : Clock I) : Prop := OtherSmall I t ∧ ¬ ∃ b, RealEdge I b t

private theorem dropped_iff (I : Input A) (t : Clock I) : DroppedAt I t ↔ smallVisit I t ∧ ¬ KeepEvent I t := by
  unfold DroppedAt OtherSmall KeepEvent
  tauto

private theorem dropped_window_count (I : Input A) (t n : ℕ) (hn : t+n ≤ I.n) :
    countUntil I (DroppedAt I) (t+n) = countUntil I (DroppedAt I) t +
      ((allRequests I t n).filter (fun p => !keepRequest I p)).length := by
  induction n generalizing t with
  | zero => simp [allRequests]
  | succ n ih =>
    have ht : t < I.n := by omega
    let j : Clock I := ⟨t,ht⟩
    have hnext := ih (t+1) (by omega)
    have hone := countUntil_succ I (DroppedAt I) j
    change countUntil I (DroppedAt I) (t+1) = countUntil I (DroppedAt I) t+(if DroppedAt I ⟨t,ht⟩ then 1 else 0) at hone
    rw [show t+(n+1) = t+1+n by omega,hnext,hone]
    by_cases hs : smallVisit I ⟨t,ht⟩
    · by_cases hk : KeepEvent I ⟨t,ht⟩
      · have hD : ¬ DroppedAt I ⟨t,ht⟩ := fun x => ((dropped_iff I _).mp x).2 hk
        have hbool := (keepReq_spec I ⟨t,ht⟩).mpr hk
        simp [allRequests,ht,hs,hD,hbool]
      · have hD : DroppedAt I ⟨t,ht⟩ := (dropped_iff I _).mpr ⟨hs,hk⟩
        have hbool : keepRequest I (request I ⟨t,ht⟩) = false := Bool.eq_false_iff.mpr (fun h => hk ((keepReq_spec I _).mp h))
        simp [allRequests,ht,hs,hD,hbool,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    · have hD : ¬ DroppedAt I ⟨t,ht⟩ := fun h => hs ((dropped_iff I _).mp h).1
      simp [allRequests,ht,hs,hD]

theorem dropped_request_count (I : Input A) :
    ((allRequests I 0 I.n).filter (fun p => !keepRequest I p)).length = (droppedSmall I).card := by
  have he := dropped_window_count I 0 I.n (by simp)
  have hn : countUntil I (DroppedAt I) I.n = (droppedSmall I).card := by
    unfold countUntil droppedSmall
    apply congrArg Finset.card
    ext u
    simp [DroppedAt]
  have hzero : countUntil I (DroppedAt I) 0 = 0 := by simp [countUntil]
  rw [Nat.zero_add,hzero,Nat.zero_add,hn] at he
  exact he.symm

/-- Once charges for deleted supplies have been counted, all request-side
charges are already paid out of W. The full graph and its pruning are
both inferred from the actual action word. -/
theorem full_comparison_le_W_add_deleted (I : Input A) (hl : I.Legal) (m : ℕ)
    (h : Schedule (fullSlots I) (fullPool I) (allRequests I 0 I.n) m) :
    m ≤ (warmTotals (book (I.frame I.n))).other+(deletedSlots I).length := by
  have hn := full_comparison_card_bound I hl m h
  rw [dropped_request_count] at hn
  have he := demand_deletion_book I hl
  omega

end BFAsymptotic.WarmClock
