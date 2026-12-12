import BFAsymptotic.WarmClockSeeds

namespace BFAsymptotic.WarmClock
open WarmSlots
open scoped Classical

variable {A : Type*}

/-- Seed demands stay in the pruned graph. Conditioning on which of them
later succeeds is not part of this deterministic restriction. -/
def SeedEvent (I : Input A) (t : Clock I) : Prop := (∃ a, SeedOpen I t a) ∨ PairBirth I t

def KeepEvent (I : Input A) (t : Clock I) : Prop := (∃ b, RealEdge I b t) ∨ SeedEvent I t

def request (I : Input A) (t : Clock I) : Request :=
  ⟨t.val,match I.action t with | .regular a => I.size a | _ => 0⟩

theorem request_eq_of_small {I : Input A} {t : Clock I} {a : A} (h : SmallAt I t a) :
    request I t = I.labelRequest t a := by simp [request,h.1,Input.labelRequest]

/-- Traverse all ticks in the actual interval, discarding only nonseed
ordinary S that did not perform a retained first service (and non-demands). -/
noncomputable def transcript (I : Input A) (start : ℕ) : ℕ → List Request
  | 0 => []
  | n+1 => if h : start < I.n then
      if KeepEvent I ⟨start,h⟩ then request I ⟨start,h⟩ :: transcript I (start+1) n
      else transcript I (start+1) n
    else []

private theorem transcript_times (I : Input A) (t n : ℕ) :
    ∀ p ∈ transcript I t n, t ≤ p.time := by
  induction n generalizing t with
  | zero => simp [transcript]
  | succ n ih =>
    intro p hp
    by_cases hv : t < I.n
    · by_cases h : KeepEvent I ⟨t,hv⟩
      · simp only [transcript,dif_pos hv,if_pos h,List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact le_rfl
        · exact (Nat.le_succ _).trans (ih _ _ hp)
      · simp only [transcript,dif_pos hv,if_neg h] at hp
        exact (Nat.le_succ _).trans (ih _ _ hp)
    · simp [transcript,hv] at hp

theorem transcript_order (I : Input A) (t n : ℕ) :
    (transcript I t n).Pairwise (fun p q => p.time ≤ q.time) := by
  induction n generalizing t with
  | zero => exact .nil
  | succ n ih =>
    by_cases hv : t < I.n
    · by_cases h : KeepEvent I ⟨t,hv⟩
      · simp only [transcript,dif_pos hv,if_pos h,List.pairwise_cons]
        exact ⟨fun p hp => (Nat.le_succ _).trans (transcript_times I (t+1) n p hp),ih _⟩
      · simp only [transcript,dif_pos hv,if_neg h]
        exact ih _
    · simp [transcript,hv]

theorem poolBefore_skip {I : Input A} {t : Clock I} (hn : ¬ ∃ b, RealEdge I b t) :
    poolBefore I (t.val+1) = poolBefore I t.val := by
  ext b
  rw [poolBefore_succ_mem]
  exact ⟨And.left,fun hb => ⟨hb,fun h => hn ⟨b,h⟩⟩⟩

noncomputable def serviced (I : Input A) (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if ht : t < I.n then
      serviced I (t+1) n + (if ∃ b, RealEdge I b ⟨t,ht⟩ then 1 else 0)
    else 0

/-- Construct the original-clock instance of the existing physical-slot
verifier. The only hypothesis on the replay is legitimacy; the pruned
queries, slot pool and edge targets are obtained from its actual actions. -/
theorem actual_physical_schedule_counted (I : Input A) (hl : I.Legal) (t n : ℕ) (hwin : t+n ≤ I.n) :
    PhysicalSchedule I.roomAtBirth (poolBefore I t) (transcript I t n) (serviced I t n) := by
  induction n generalizing t with
  | zero => exact .nil _
  | succ n ih =>
    have ht : t < I.n := by omega
    let j : Clock I := ⟨t,ht⟩
    have htail : t+1+n ≤ I.n := by omega
    have hk := ih (t+1) htail
    by_cases hm : ∃ b, RealEdge I b j
    · obtain ⟨b,hb⟩ := hm
      obtain ⟨a,ha⟩ := hb.2.2
      have hkeep : KeepEvent I ⟨t,ht⟩ := Or.inl ⟨b,hb⟩
      have he := poolBefore_take hb
      have he' : poolBefore I (t+1) = (poolBefore I t).erase b := he
      rw [he'] at hk
      have hreq := request_eq_of_small ha
      have hs : PhysicalService I.roomAtBirth (poolBefore I t) (request I j) (some b) := by
        rw [hreq]
        exact physical_take_of_edge hb ha
      have hex : ∃ b, RealEdge I b ⟨t,ht⟩ := ⟨b,hb⟩
      simp only [transcript,dif_pos ht,if_pos hkeep,serviced,if_pos hex]
      exact .take b hs hk
    · have he : poolBefore I (t+1) = poolBefore I t := poolBefore_skip hm
      rw [he] at hk
      have hn : ¬ ∃ b, RealEdge I b ⟨t,ht⟩ := hm
      by_cases hseed : SeedEvent I j
      · have hkeep : KeepEvent I ⟨t,ht⟩ := Or.inr hseed
        have hs : PhysicalService I.roomAtBirth (poolBefore I t) (request I j) none := by
          rcases hseed with ⟨a,ha⟩ | hp
          · rw [request_eq_of_small ha.1]
            exact physical_skip_open ha
          · have hp' := hp
            obtain ⟨a,_,_,ha,_,_,_⟩ := hp'
            rw [request_eq_of_small ha]
            exact physical_skip_pair I hl ha hp
        simp only [transcript,dif_pos ht,if_pos hkeep,serviced,if_neg hn,Nat.add_zero]
        exact .skip hs hk
      · have hkeep : ¬ KeepEvent I ⟨t,ht⟩ := fun h => h.elim hm hseed
        simpa only [transcript,dif_pos ht,if_neg hkeep,serviced,if_neg hn,Nat.add_zero] using hk

theorem actual_physical_schedule (I : Input A) (hl : I.Legal) (t n : ℕ) (hwin : t+n ≤ I.n) :
    ∃ k, PhysicalSchedule I.roomAtBirth (poolBefore I t) (transcript I t n) k :=
  ⟨_,actual_physical_schedule_counted I hl t n hwin⟩

/-- The real retained services are optimal in their proper pruned graph.
This uses the earlier exchange proof, not a different matching algorithm. -/
theorem actual_retained_optimal (I : Input A) (hl : I.Legal) :
    ∃ k, PhysicalSchedule I.roomAtBirth (poolBefore I 0) (transcript I 0 I.n) k ∧
      ∀ m, Schedule I.roomAtBirth (poolBefore I 0) (transcript I 0 I.n) m → m ≤ k := by
  obtain ⟨k,hk⟩ := actual_physical_schedule I hl 0 I.n (by simp)
  exact ⟨k,hk,fun _ h => tight_optimal (physical_tight hk) (transcript_order I _ _) h⟩

/-- Once the cardinality bookkeeping identifies a deletion with the actual
pruned graph, reuse the one-vertex charge lemma; no independent matching
witness for the pruned graph is assumed. -/
theorem actual_pruning_comparison {I : Input A} (hl : I.Legal) {pool : Finset (Clock I)}
    {qs m} (hs : qs.Pairwise (fun p q => p.time ≤ q.time))
    (hc : Schedule I.roomAtBirth pool qs m) (deleted : List (Clock I)) (keep : Request → Bool)
    (hd : deleted.foldl Finset.erase pool = poolBefore I 0)
    (hq : qs.filter keep = transcript I 0 I.n) :
    ∃ k, PhysicalSchedule I.roomAtBirth (poolBefore I 0) (transcript I 0 I.n) k ∧
      m ≤ k+deleted.length+(qs.filter (fun p => !keep p)).length := by
  obtain ⟨k,hk,_⟩ := actual_retained_optimal I hl
  exact ⟨k,hk,matching_bound_of_physical_pruning hs hc deleted keep (hd.symm ▸ hq.symm ▸ hk)⟩

end BFAsymptotic.WarmClock
