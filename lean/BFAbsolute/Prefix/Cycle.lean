import BFShared
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BFAbsolute.Prefix

/-- Max of the last window of `n` heights, starting at position `i`. -/
noncomputable def windowPeak (H : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (i : ℕ) : ℝ :=
  (Finset.range n).sup' ⟨0, Finset.mem_range.mpr hn⟩ (fun j => H (i + j))

private theorem height_le_window (H : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (i j : ℕ)
    (hj : j < n) : H (i + j) ≤ windowPeak H n hn i :=
  Finset.le_sup' (s := Finset.range n) (fun k => H (i + k)) (Finset.mem_range.mpr hj)

theorem windowPeak_succ (H : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (i : ℕ)
    (h : H i ≤ H (i + n)) : windowPeak H n hn (i + 1) = max (windowPeak H n hn i) (H (i + n)) := by
  have hlast : H (i + n) ≤ windowPeak H n hn (i + 1) := by
    have h' := height_le_window H n hn (i + 1) (n - 1) (by omega)
    rwa [show i + 1 + (n - 1) = i + n by omega] at h'
  apply le_antisymm
  · apply Finset.sup'_le
    intro j hj
    have hj' := Finset.mem_range.mp hj
    change H (i + 1 + j) ≤ _
    by_cases he : j + 1 = n
    · rw [show i + 1 + j = i + n by omega]
      exact le_max_right _ _
    · rw [show i + 1 + j = i + (j + 1) by omega]
      exact (height_le_window H n hn i (j + 1) (by omega)).trans (le_max_left _ _)
  · apply max_le _ hlast
    apply Finset.sup'_le
    intro j hj
    have hj' := Finset.mem_range.mp hj
    change H (i + j) ≤ _
    by_cases he : j = 0
    · simpa [he] using h.trans hlast
    · rw [show i + j = i + 1 + (j - 1) by omega]
      exact height_le_window H n hn (i + 1) (j - 1) (by omega)

private theorem shifted_window (H : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (d : ℝ)
    (h : ∀ i, H (i + n) = H i + d) : windowPeak H n hn n = windowPeak H n hn 0 + d := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro j hj
    change H (n + j) ≤ _
    rw [Nat.add_comm n j, h j]
    exact add_le_add_right (by simpa using height_le_window H n hn 0 j (Finset.mem_range.mp hj)) _
  · apply (le_sub_iff_add_le).mp
    apply Finset.sup'_le
    intro j hj
    change H (0 + j) ≤ _
    rw [Nat.zero_add]
    apply (le_sub_iff_add_le).mpr
    rw [← h j, Nat.add_comm j n]
    exact height_le_window H n hn n j (Finset.mem_range.mp hj)

private theorem sum_successive_diff (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (f (i + 1) - f i) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

/-- ABS-HD-CYCLE. For all starting positions in one cycle, the increases of
the endpoint record add to the positive total drift. No unique-maximum
assumption is needed; a tied endpoint contributes zero. -/
theorem cyclic_record_sum (H : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (d : ℝ)
    (h : ∀ i, H (i + n) = H i + d) :
    ∑ i ∈ Finset.range n, max (H (i + n) - windowPeak H n hn i) 0 = max d 0 := by
  by_cases hd : 0 ≤ d
  · have hpoint (i : ℕ) : max (H (i + n) - windowPeak H n hn i) 0 =
        windowPeak H n hn (i + 1) - windowPeak H n hn i := by
      have hi : H i ≤ H (i + n) := by rw [h]; exact le_add_of_nonneg_right hd
      rw [windowPeak_succ H n hn i hi]
      rcases le_total (H (i + n)) (windowPeak H n hn i) with hr | hr
      · rw [max_eq_left hr, sub_self, max_eq_right (sub_nonpos.mpr hr)]
      · rw [max_eq_right hr, max_eq_left (sub_nonneg.mpr hr)]
    simp only [hpoint, sum_successive_diff, shifted_window H n hn d h, max_eq_left hd]
    ring
  · rw [max_eq_right (le_of_not_ge hd)]
    apply Finset.sum_eq_zero
    intro i _
    apply max_eq_right
    have hs : H i ≤ windowPeak H n hn i := by simpa using height_le_window H n hn i 0 hn
    rw [h]
    linarith only [hs, show d < 0 from lt_of_not_ge hd]

end BFAbsolute.Prefix
