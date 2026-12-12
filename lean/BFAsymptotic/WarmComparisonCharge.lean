import BFAsymptotic.WarmSupplyCharge

namespace BFAsymptotic.WarmClock
open WarmSlots WarmLogged
open scoped Classical

variable {A : Type*}

/-- A clock edge set can be scanned as the original abstract schedule.
Taking a slot erases its edge, and no other need or future slot is lost
because both coordinates of the edge set were injective. -/
theorem schedule_of_clock_edges (I : Input A) (slots : Clock I → Slot) (cursor n : ℕ)
    (hw : cursor+n ≤ I.n) (E : Finset (Clock I × Clock I)) (pool : Finset (Clock I))
    (hm : NoReuse I E)
    (he : ∀ b u, (b,u) ∈ E → cursor ≤ u.val ∧ u.val < cursor+n ∧ b ∈ pool ∧
      ∃ a, SmallAt I u a ∧ Fits slots b (I.labelRequest u a)) :
    Schedule slots pool (allRequests I cursor n) E.card := by
  induction n generalizing cursor E pool with
  | zero =>
    have hempty : E = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro ⟨b,t⟩ ht
      obtain ⟨h₁,h₂,_,_⟩ := he b t ht
      omega
    simp only [allRequests,hempty,Finset.card_empty]
    exact .nil _
  | succ n ih =>
    have hc : cursor < I.n := by omega
    let t : Clock I := ⟨cursor,hc⟩
    by_cases hhit : ∃ b, (b,t) ∈ E
    · obtain ⟨b,hb⟩ := hhit
      obtain ⟨_,_,hpool,a,ha,hfit⟩ := he b t hb
      let E' := E.erase (b,t)
      have hm' : NoReuse I E' := ⟨fun b u v hu hv => hm.1 b u v (Finset.mem_of_mem_erase hu) (Finset.mem_of_mem_erase hv),
        fun b c v hb hc => hm.2 b c v (Finset.mem_of_mem_erase hb) (Finset.mem_of_mem_erase hc)⟩
      have he' : ∀ c u, (c,u) ∈ E' → cursor+1 ≤ u.val ∧ u.val < cursor+1+n ∧ c ∈ pool.erase b ∧
          ∃ a, SmallAt I u a ∧ Fits slots c (I.labelRequest u a) := by
        intro c u hce
        obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hce
        obtain ⟨hu₁,hu₂,hc',hf⟩ := he c u hmem
        have hct : u ≠ t := fun hu => hne (Prod.ext (hu ▸ hm.2 c b t (hu ▸ hmem) hb) hu)
        have hcb : c ≠ b := fun heq => hct (hm.1 b u t (heq ▸ hmem) hb)
        have hlt : cursor+1 ≤ u.val := by
          by_contra! hh
          exact hct (Fin.ext (by change u.val = cursor; omega))
        exact ⟨hlt,by omega,Finset.mem_erase.mpr ⟨hcb,hc'⟩,hf⟩
      have hs := ih (cursor+1) (by omega) E' (pool.erase b) hm' he'
      have hcard : E.card = E'.card+1 := by
        change E.card = (E.erase (b,t)).card+1
        rw [Finset.card_erase_of_mem hb]
        have hp := Finset.card_pos.mpr ⟨_,hb⟩
        omega
      have hvisit : smallVisit I ⟨cursor,hc⟩ := ⟨a,ha⟩
      simp only [allRequests,dif_pos hc,if_pos hvisit,hcard]
      exact .take b hpool (by rwa [request_eq_of_small ha]) hs
    · have he' : ∀ b u, (b,u) ∈ E → cursor+1 ≤ u.val ∧ u.val < cursor+1+n ∧ b ∈ pool ∧
          ∃ a, SmallAt I u a ∧ Fits slots b (I.labelRequest u a) := by
        intro b u hbu
        obtain ⟨hu₁,hu₂,hpool,hfit⟩ := he b u hbu
        have hlt : cursor+1 ≤ u.val := by
          by_contra! hh
          have hue : u = t := Fin.ext (by change u.val = cursor; omega)
          exact hhit ⟨b,hue ▸ hbu⟩
        exact ⟨hlt,by omega,hpool,hfit⟩
      have hs := ih (cursor+1) (by omega) E pool hm he'
      by_cases hvisit : smallVisit I ⟨cursor,hc⟩
      · simpa only [allRequests,dif_pos hc,if_pos hvisit] using Schedule.skip (p := request I t) hs
      · simpa only [allRequests,dif_pos hc,if_neg hvisit] using hs

/-- Apply the actual-clock deletion budget directly to two comparison
matching edge sets with the disjoint LS/SS reservation. -/
theorem joint_clock_comparison (I : Input A) [DecidableEq A] (hl : I.Legal) (hu : I.Distinct)
    (reserved : Finset A) (ls ss : Finset (Clock I × Clock I)) (u : ℕ) (hn : I.extraCount I.n ≤ u)
    (hls : NoReuse I ls) (hss : NoReuse I ss)
    (hL : ∀ b v, (b,v) ∈ ls → LargeRelease I b ∧ Eligible reserved true I v)
    (hS : ∀ b v, (b,v) ∈ ss → PairBirth I b ∧ Eligible reserved false I v)
    (hfit : ∀ b t, (b,t) ∈ ls ∪ ss → ∃ a, SmallAt I t a ∧ Fits (fullSlots I) b (I.labelRequest t a)) :
    ls.card+ss.card ≤ (warmTotals (book (I.frame I.n))).gain+u := by
  obtain ⟨hcard,hm,_⟩ := comparison_union I hu reserved ls ss hls hss hL hS
  have hs := schedule_of_clock_edges I (fullSlots I) 0 I.n (by simp) (ls ∪ ss) (fullPool I) hm (fun b t h => by
    have hb : b ∈ fullPool I := by
      rcases Finset.mem_union.mp h with h | h
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl (hL b t h).1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr (hS b t h).1⟩
    exact ⟨Nat.zero_le _,by rw [Nat.zero_add]; exact t.isLt,hb,hfit b t h⟩)
  rw [← hcard]
  exact clock_matching_charge I hl u _ hn hs

end BFAsymptotic.WarmClock
