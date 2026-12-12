import BFAbsolute.Rank78.Clock

namespace BFAbsolute.Rank78

open scoped BigOperators

noncomputable section

/-- Exactly `s-a` grid ticks lie in the half-open time window `(a/m,s/m]`.
The natural subtraction also covers an empty or reversed window. -/
theorem card_window_ticks {m : ℕ} (a s : ℕ) (hs : s ≤ m) :
    (Finset.univ.filter fun j : Fin m => a ≤ j.val ∧ j.val < s).card = s - a := by
  classical
  let S := (Finset.univ : Finset (Fin m)).filter fun j => a ≤ j.val ∧ j.val < s
  let f (j : Fin m) (hj : j ∈ S) : Fin (s - a) := ⟨j.val - a, by
    have h := (Finset.mem_filter.mp hj).2
    omega⟩
  have he : S.card = (Finset.univ : Finset (Fin (s - a))).card := by
    apply Finset.card_bij f
    · intro j hj
      exact Finset.mem_univ _
    · intro j hj k hk hjk
      have h₁ := (Finset.mem_filter.mp hj).2
      have h₂ := (Finset.mem_filter.mp hk).2
      have hh : j.val - a = k.val - a := congrArg Fin.val hjk
      exact Fin.ext (by omega)
    · intro j _
      have hj := j.isLt
      let k : Fin m := ⟨a + j.val, by omega⟩
      refine ⟨k, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [k]; omega⟩
      · apply Fin.ext
        change a + j.val - a = j.val
        omega
  simpa only [S, Finset.card_univ, Fintype.card_fin] using he

theorem clock_window_mean {n m : ℕ} (hm : 0 < m) (i : Fin n) (a s : ℕ) (hs : s ≤ m) :
    finiteMean (fun x : ClockSample n m => if a ≤ (x.1 i).val ∧ (x.1 i).val < s then (1 : ℝ) else 0) =
      ((s - a : ℕ) : ℝ) / (m : ℝ) := by
  rw [clockTick_mean hm i (fun j : Fin m => if a ≤ j.val ∧ j.val < s then (1 : ℝ) else 0)]
  unfold finiteMean
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card_window_ticks a s hs, Fintype.card_fin]

/-- An aligned certificate cell has exactly `q` ticks in a refined grid.
Thus a per-cell constant envelope can be integrated by counting, rather than
proving convergence of a general Riemann sum. -/
theorem card_aligned_cell (G q a : ℕ) (ha : a < G) :
    (Finset.univ.filter fun j : Fin (G * q) =>
      a * q ≤ j.val ∧ j.val < (a + 1) * q).card = q := by
  rw [card_window_ticks _ _ (Nat.mul_le_mul_right q (Nat.succ_le_of_lt ha)), Nat.succ_mul]
  omega

end

end BFAbsolute.Rank78
