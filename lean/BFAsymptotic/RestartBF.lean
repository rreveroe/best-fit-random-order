import BFShared.State

namespace BFAsymptotic
open BFShared

/-- Every load in the old prefix rejects the smallest possible arrival. -/
def ClosedPrefix (s : State) (minimum : ℝ) : Prop := ∀ a ∈ s, 1 < a + minimum

private def shiftedBin (s t : State) (j : Fin t.length) : Fin (s ++ t).length :=
  ⟨s.length+j.val, by simpa only [List.length_append] using Nat.add_lt_add_left j.isLt s.length⟩

private theorem shifted_load (s t : State) (j : Fin t.length) :
    (s ++ t).get (shiftedBin s t j) = t.get j := by
  change (s ++ t)[s.length+j.val]'(shiftedBin s t j).isLt = t[j.val]
  simp [List.getElem_append_right]

private theorem split_old_new (s t : State) (i : Fin (s ++ t).length) :
    (∃ a ∈ s, (s ++ t).get i = a) ∨ ∃ j : Fin t.length, i = shiftedBin s t j := by
  by_cases h : i.val < s.length
  · refine Or.inl ⟨s[i.val], List.getElem_mem _, ?_⟩
    exact List.getElem_append_left h
  · have hi : i.val < s.length + t.length := by simpa only [List.length_append] using i.isLt
    let j : Fin t.length := ⟨i.val-s.length, by omega⟩
    exact Or.inr ⟨j, Fin.ext (by dsimp [shiftedBin, j]; omega)⟩

/-- Closed boxes stay in opening order, but impose no choices on the next
placement. The oldest-tie rule is preserved by an index shift. -/
theorem step_after_closed_prefix (s t : State) (minimum x : ℝ) (h : ClosedPrefix s minimum)
    (hx : minimum ≤ x) : step (s ++ t) x = s ++ step t x := by
  have blocked (a : ℝ) (ha : a ∈ s) : 1 < a + x :=
    (h a ha).trans_le (add_le_add_left hx a)
  cases ht : target t x with
  | none =>
    have ha : target (s ++ t) x = none := by
      apply (target_eq_none_iff _ _).mpr
      intro i
      rcases split_old_new s t i with ⟨a, ha, e⟩ | ⟨j, rfl⟩
      · exact e ▸ blocked a ha
      · rw [shifted_load]
        exact (target_eq_none_iff t x).mp ht j
    simp [step, ha, ht, List.append_assoc]
  | some j =>
    obtain ⟨hf, hm, htie⟩ := (target_eq_some_iff t x j).mp ht
    have hj : target (s ++ t) x = some (shiftedBin s t j) := by
      apply (target_eq_some_iff _ _ _).mpr
      rw [shifted_load]
      refine ⟨hf, ?_, ?_⟩
      · intro i hi
        rcases split_old_new s t i with ⟨a, ha, e⟩ | ⟨k, rfl⟩
        · rw [e] at hi
          exact False.elim ((not_lt_of_ge hi) (blocked a ha))
        · rw [shifted_load] at hi ⊢
          exact hm k hi
      · intro i hi he
        rcases split_old_new s t i with ⟨a, ha, e⟩ | ⟨k, rfl⟩
        · rw [e] at hi
          exact False.elim ((not_lt_of_ge hi) (blocked a ha))
        · rw [shifted_load] at hi he
          exact Nat.add_le_add_left (htie k hi he) s.length
    simp only [step, hj, ht]
    rw [shifted_load]
    change (s ++ t).set (s.length+j.val) (t.get j + x) = s ++ t.set j.val (t.get j + x)
    rw [List.set_append_right _ _ (Nat.le_add_right _ _)]
    simp

/-- L4-RESET: at a time with no usable box, the continuing run has exactly
the loads of a fresh run after the permanently closed prefix. No non-empty
box is deleted from the true shared state or dropped from the cost. -/
theorem run_after_closed_prefix (s t : State) (minimum : ℝ) (xs : List ℝ)
    (hs : ClosedPrefix s minimum) (hx : ∀ x ∈ xs, minimum ≤ x) :
    runFrom (s ++ t) xs = s ++ runFrom t xs := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    change runFrom (step (s ++ t) x) xs = s ++ runFrom (step t x) xs
    rw [step_after_closed_prefix s t minimum x hs (hx x (by simp))]
    exact ih (step t x) (fun a ha => hx a (List.mem_cons_of_mem _ ha))

theorem closed_cut_factorizes {minimum : ℝ} (u v : List ℝ)
    (h : ClosedPrefix (runFrom [] u) minimum) (hv : ∀ x ∈ v, minimum ≤ x) :
    runFrom [] (u ++ v) = runFrom [] u ++ runFrom [] v := by
  rw [runFrom_append]
  have he := run_after_closed_prefix (runFrom [] u) [] minimum v h hv
  rwa [List.append_nil] at he

end BFAsymptotic
