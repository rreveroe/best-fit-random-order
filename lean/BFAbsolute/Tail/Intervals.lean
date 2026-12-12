import BFAbsolute.Tail.Cover

namespace BFAbsolute.Tail

/-- A family of disjoint *closed* intervals, in increasing order, wholly inside
`[lo,n)`. Eligibility describes support positions, not unused gap labels. -/
inductive IntervalPack (eligible : ℕ → ℕ → Prop) (n : ℕ) : ℕ → ℕ → Prop
  | empty (lo : ℕ) : IntervalPack eligible n lo 0
  | cons {lo a b j : ℕ} (ha : lo ≤ a) (hab : a ≤ b) (hb : b < n)
      (he : eligible a b) (rest : IntervalPack eligible n (b + 1) j) :
      IntervalPack eligible n lo (j + 1)

theorem IntervalPack.lower_start {eligible : ℕ → ℕ → Prop} {n l l' j : ℕ}
    (hl : l ≤ l') (h : IntervalPack eligible n l' j) : IntervalPack eligible n l j := by
  cases h with
  | empty _ => exact .empty _
  | cons ha hab hb he rest => exact .cons (hl.trans ha) hab hb he rest

private def CanFinish (eligible : ℕ → ℕ → Prop) (n lo stop : ℕ) : Prop :=
  ∃ a, lo ≤ a ∧ a ≤ stop ∧ stop < n ∧ eligible a stop

/-- Choose the earliest finishing interval and restart strictly after its finish.
Fuel only ensures termination. With fuel `n - lo` the result is exact. -/
noncomputable def earliestScore (eligible : ℕ → ℕ → Prop) (n : ℕ) : ℕ → ℕ → ℕ
  | lo, 0 => 0
  | lo, r + 1 => by
    classical
    exact if h : ∃ b, CanFinish eligible n lo b then earliestScore eligible n (Nat.find h + 1) r + 1 else 0

/-- ABS-T-GREEDY: the score is attainable and dominates every disjoint closed-interval family. -/
theorem earliest_finish_optimal (eligible : ℕ → ℕ → Prop) (n lo fuel : ℕ)
    (hfuel : n - lo ≤ fuel) :
    IntervalPack eligible n lo (earliestScore eligible n lo fuel) ∧
      ∀ j, IntervalPack eligible n lo j → j ≤ earliestScore eligible n lo fuel := by
  classical
  induction fuel generalizing lo with
  | zero =>
    simp only [earliestScore]
    refine ⟨.empty _, ?_⟩
    intro j hj
    cases hj with
    | empty => exact le_refl _
    | cons ha hab hb _ _ => omega
  | succ fuel ih =>
    by_cases h : ∃ b, CanFinish eligible n lo b
    · rw [earliestScore, dif_pos h]
      let b := Nat.find h
      obtain ⟨a, ha, hab, hb, he⟩ := Nat.find_spec h
      have hfuel' : n - (b + 1) ≤ fuel := by change lo ≤ a at ha; change a ≤ b at hab; omega
      obtain ⟨hpack, hmax⟩ := ih (b + 1) hfuel'
      change IntervalPack eligible n lo (earliestScore eligible n (b + 1) fuel + 1) ∧ _
      refine ⟨.cons ha hab hb he hpack, ?_⟩
      intro j hj
      cases hj with
      | empty => exact Nat.zero_le _
      | @cons _ a' b' j' ha' hab' hb' he' rest =>
        have hmin : b ≤ b' := Nat.find_min' h ⟨a', ha', hab', hb', he'⟩
        exact Nat.succ_le_succ (hmax j' (IntervalPack.lower_start (Nat.succ_le_succ hmin) rest))
    · rw [earliestScore, dif_neg h]
      refine ⟨.empty _, ?_⟩
      intro j hj
      cases hj with
      | empty => exact le_refl _
      | @cons _ a b _ ha hab hb he _ => exact (h ⟨b, a, ha, hab, hb, he⟩).elim

/-- Certified flags on a projected core slot. A neutral slot has none of them. -/
structure CoreFlags where
  broad : Prop
  narrow : Prop
  small : Prop
  starter : Prop
  target : Prop

def CoreFlags.subflags (A B : CoreFlags) : Prop :=
  (A.broad → B.broad) ∧ (A.narrow → B.narrow) ∧ (A.small → B.small) ∧
    (A.starter → B.starter) ∧ (A.target → B.target)

/-- The four three-slot seed types followed by a strictly later target, or persistent LT.
A possible gap is part of the interval and cannot be packed a second time. -/
def waitingEligible (w : ℕ → CoreFlags) (start stop : ℕ) : Prop :=
  (start < stop ∧ (w start).starter ∧ (w stop).target) ∨
    (start + 2 < stop ∧
      (((w start).broad ∧ (w (start + 1)).narrow ∧ (w (start + 2)).broad ∧ (w stop).broad) ∨
       ((w start).narrow ∧ (w (start + 1)).broad ∧ (w (start + 2)).narrow ∧ (w stop).broad) ∨
       ((w start).narrow ∧ (w (start + 1)).broad ∧ (w (start + 2)).broad ∧ (w stop).narrow) ∨
       ((w start).small ∧ (w (start + 1)).small ∧ (w (start + 2)).small ∧ (w stop).small)))

theorem waitingEligible_mono {u v : ℕ → CoreFlags} (h : ∀ i, (u i).subflags (v i)) {a b : ℕ} :
    waitingEligible u a b → waitingEligible v a b := by
  rintro (⟨hab, hs, ht⟩ | ⟨hab, hw⟩)
  · exact Or.inl ⟨hab, (h a).2.2.2.1 hs, (h b).2.2.2.2 ht⟩
  refine Or.inr ⟨hab, ?_⟩
  rcases hw with ⟨ha, ha1, ha2, hb⟩ | ⟨ha, ha1, ha2, hb⟩ | ⟨ha, ha1, ha2, hb⟩ | ⟨ha, ha1, ha2, hb⟩
  · exact Or.inl ⟨(h a).1 ha, (h (a + 1)).2.1 ha1, (h (a + 2)).1 ha2, (h b).1 hb⟩
  · exact Or.inr (Or.inl ⟨(h a).2.1 ha, (h (a + 1)).1 ha1, (h (a + 2)).2.1 ha2, (h b).1 hb⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨(h a).2.1 ha, (h (a + 1)).1 ha1, (h (a + 2)).1 ha2, (h b).2.1 hb⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨(h a).2.2.1 ha, (h (a + 1)).2.2.1 ha1, (h (a + 2)).2.2.1 ha2, (h b).2.2.1 hb⟩))

private theorem IntervalPack.mono_eligible {p q : ℕ → ℕ → Prop} {n l j : ℕ}
    (hm : ∀ a b, p a b → q a b) (h : IntervalPack p n l j) : IntervalPack q n l j := by
  induction h with
  | empty l => exact .empty l
  | cons ha hab hb he _ ih => exact .cons ha hab hb (hm _ _ he) ih

/-- Neutralizing marks in place cannot improve the optimal score. -/
theorem waiting_score_mono {u v : ℕ → CoreFlags} (h : ∀ i, (u i).subflags (v i))
    (n lo : ℕ) : earliestScore (waitingEligible u) n lo (n - lo) ≤ earliestScore (waitingEligible v) n lo (n - lo) := by
  have hu := (earliest_finish_optimal (waitingEligible u) n lo (n - lo) le_rfl).1
  have hv := (earliest_finish_optimal (waitingEligible v) n lo (n - lo) le_rfl).2
  exact hv _ (hu.mono_eligible (fun _ _ => waitingEligible_mono h))

end BFAbsolute.Tail
