import BFAsymptotic.WarmCreditTally

namespace BFAsymptotic.WarmClock
open BFShared WarmLogged WarmTag
open scoped Classical

variable {A : Type*}

private theorem birth_shape {I : Input A} {b : Clock I} (h : Birth I b) :
    ∃ j z, I.dest b = some j ∧ (I.frame (b.val+1))[j]? = some z ∧
      (z.log.tags = [L] ∨ z.log.tags = [S,S]) := by
  rcases h with h | h
  · obtain ⟨a,ha,hsize,hj⟩ := h
    have ht : target (loads (I.frame b.val)) (I.size a) = none := by
      cases ht : target (loads (I.frame b.val)) (I.size a) with
      | none => rfl
      | some i =>
        have hi : i.val < (I.frame b.val).length := by simpa [loads] using i.isLt
        simp only [Input.dest,ha,land,ht,Option.map_some,Option.getD_some,Option.some.injEq] at hj
        omega
    have hrole : role (I.size a) = L := if_pos hsize
    exact ⟨_,⟨I.size a,false,[L]⟩,hj,by simp [Input.frame,ha,replay,ht,hrole,openBin],Or.inl rfl⟩
  · obtain ⟨a,j,p,ha,hj,hp,hseed⟩ := h
    have hact : land I.size (I.frame b.val) (.regular a) = some j := by
      simpa only [Input.dest,ha.1] using hj
    obtain ⟨z,hz,hput⟩ := regular_landing I.size (I.frame b.val) a j hact
    have hrole : role (I.size a) = S := if_neg (not_lt_of_ge ha.2)
    have he := hput _ hp
    exact ⟨j,z,hj,by simpa only [Input.frame,ha.1] using hz,Or.inr (by simp [he,put,hrole,hseed.2])⟩

/-- A retained first service is one of the W visits, never a seed. Thus
it is removed from the W deletion budget when the service is retained. -/
theorem retained_service_is_W {I : Input A} {b t : Clock I} (he : RealEdge I b t) : OtherSmall I t := by
  refine ⟨he.2.2,?_⟩
  obtain ⟨j,z,hj,hjt,hz,ht⟩ := same_until_first he.1 he.2.1
  obtain ⟨j',z',hj',hz',hs⟩ := birth_shape he.1
  have hjj := Option.some.inj (hj.symm.trans hj')
  subst j'
  have hzz := Option.some.inj (hz.symm.trans hz')
  subst z'
  rintro (⟨a,ha⟩ | hpair)
  · have hnew : I.dest t = some (I.frame t.val).length := by simp [Input.dest,ha.1.1,land,ha.2]
    have hlen := Option.some.inj (hjt.symm.trans hnew)
    have hlt := (List.getElem?_eq_some_iff.mp ht).choose
    omega
  · obtain ⟨a,d,y,ha,hd,hy,hseed⟩ := hpair
    have heq := Option.some.inj (hjt.symm.trans hd)
    subst d
    have heq := Option.some.inj (ht.symm.trans hy)
    subst y
    rcases hs with h | h <;> have hh := hseed.2 <;> rw [h] at hh <;> contradiction

noncomputable def serviceTimes (I : Input A) : Finset (Clock I) :=
  Finset.univ.filter (fun t => ∃ b, RealEdge I b t)

noncomputable def droppedSmall (I : Input A) : Finset (Clock I) :=
  Finset.univ.filter (fun t => OtherSmall I t ∧ ¬ ∃ b, RealEdge I b t)

/-- On the original clock, keeping the actual first services pays each
nonseed request exactly once: either as a service or as a deleted demand. -/
theorem demand_deletion_book (I : Input A) (hl : I.Legal) :
    (serviceTimes I).card+(droppedSmall I).card = (warmTotals (book (I.frame I.n))).other := by
  let W := Finset.univ.filter (fun u : Clock I => OtherSmall I u)
  have hW : W.card = (warmTotals (book (I.frame I.n))).other := by
    rw [(credit_tallies I hl I.n le_rfl).1,countUntil]
    apply congrArg Finset.card
    ext u
    simp [W]
  have hs : W.filter (fun u => ∃ b, RealEdge I b u) = serviceTimes I := by
    ext u
    simp only [W,serviceTimes,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨And.right,fun ⟨b,hb⟩ => ⟨retained_service_is_W hb,⟨b,hb⟩⟩⟩
  have hd : W.filter (fun u => ¬ ∃ b, RealEdge I b u) = droppedSmall I := by
    ext u
    simp [W,droppedSmall]
  rw [← hW, ← hs, ← hd]
  exact Finset.filter_card_add_filter_neg_card_eq_card (s := W) _

private theorem serviced_countUntil (I : Input A) (t n : ℕ) (ht : t+n ≤ I.n) :
    countUntil I (fun u => ∃ b, RealEdge I b u) (t+n) =
      countUntil I (fun u => ∃ b, RealEdge I b u) t+serviced I t n := by
  induction n generalizing t with
  | zero => simp [serviced]
  | succ n ih =>
    have hti : t < I.n := by omega
    have hnext := ih (t+1) (by omega)
    have hone := countUntil_succ I (fun u => ∃ b, RealEdge I b u) ⟨t,hti⟩
    rw [show t+(n+1)=t+1+n by omega,hnext,hone]
    by_cases h : ∃ b, RealEdge I b (⟨t,hti⟩ : Clock I) <;>
      simp [serviced,hti,h,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- The physical verifier uses exactly the cardinal of the actual service
clocks. In particular its service count and the deleted W requests
partition the real W ledger, not an arbitrary number of matched edges. -/
theorem counted_retained_schedule (I : Input A) (hl : I.Legal) :
    WarmSlots.PhysicalSchedule I.roomAtBirth (poolBefore I 0) (transcript I 0 I.n) (serviceTimes I).card := by
  have h := actual_physical_schedule_counted I hl 0 I.n (by simp)
  have he := serviced_countUntil I 0 I.n (by simp)
  have hrel : countUntil I (fun u => ∃ b, RealEdge I b u) I.n = (serviceTimes I).card := by
    unfold countUntil serviceTimes
    apply congrArg Finset.card
    ext u
    simp
  have hzero : countUntil I (fun u => ∃ b, RealEdge I b u) 0 = 0 := by simp [countUntil]
  rw [Nat.zero_add,hzero,Nat.zero_add,hrel] at he
  exact he.symm ▸ h

end BFAsymptotic.WarmClock
