import BFShared.Run

namespace BFShared

/-- The left member of a pair is the earlier bin; equal loads need not be the same bin. -/
private abbrev Separated (s : State) : Prop := s.Pairwise (fun a b => 1 < a + b)

private theorem load_le_after_fill (s : State) (k : Fin s.length) (x : ℝ) (hx : 0 ≤ x)
    (i : ℕ) (hi : i < s.length) :
    s[i] ≤ (s.set k.val (s.get k + x))[i]'(by simpa using hi) := by
  by_cases hk : k.val = i
  · subst i
    rw [List.getElem_set_self]
    exact le_add_of_nonneg_right hx
  · simp [List.getElem_set_ne hk]

private theorem separated_step {s : State} {x : ℝ} (hs : Separated s) (hx : 0 ≤ x) :
    Separated (step s x) := by
  unfold step
  cases ht : target s x with
  | none =>
    apply List.pairwise_append.mpr
    refine ⟨hs, by simp, ?_⟩
    intro a ha b hb
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
    have hb' : b = x := by simpa using hb
    rw [hb']
    exact (target_eq_none_iff s x).mp ht i
  | some k =>
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    have hi' : i < s.length := by simpa using hi
    have hj' : j < s.length := by simpa using hj
    exact (List.pairwise_iff_getElem.mp hs i j hi' hj' hij).trans_le
      (add_le_add (load_le_after_fill s k x hx i hi') (load_le_after_fill s k x hx j hj'))

/-- Preservation needs the invariant at the initial state; it is not a warm-start claim. -/
private theorem separated_runFrom (s : State) (xs : List ℝ) (hs : Separated s)
    (hxs : ∀ x ∈ xs, 0 ≤ x) : Separated (runFrom s xs) := by
  induction xs generalizing s with
  | nil => exact hs
  | cons x xs ih =>
    exact ih (step s x) (separated_step hs (hxs x (by simp)))
      (fun y hy => hxs y (List.mem_cons_of_mem _ hy))

/-- SH-PAIR. Any two distinct bins in a prefix reached from the empty state have total load > 1. -/
theorem pair_load_gt_one (I : Instance) (π : Order I) (t : ℕ) (_ht : t ≤ I.n)
    (i j : Fin (stateAfter I π t).length) (hij : i ≠ j) :
    1 < (stateAfter I π t).get i + (stateAfter I π t).get j := by
  have hs : Separated (stateAfter I π t) := by
    apply separated_runFrom [] _ (by simp [Separated])
    intro x hx
    obtain ⟨label, _, rfl⟩ := List.mem_map.mp hx
    exact (I.size_pos label).le
  have h := List.pairwise_iff_getElem.mp hs
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact h i j i.isLt j.isLt hlt
  · rw [add_comm]
    exact h j i j.isLt i.isLt hgt

end BFShared
