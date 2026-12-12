import BFAbsolute.Prefix.Cycle
import BFAbsolute.Prefix.IID
import Mathlib.Algebra.Order.Group.Finset

namespace BFAbsolute.Prefix

/-- A word on a finite slot set, extended by zero away from that set. -/
noncomputable def wordStep {n : ℕ} (w : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : i < n then w ⟨i, h⟩ else 0

@[simp] theorem wordStep_val {n : ℕ} (w : Fin n → ℝ) (i : Fin n) : wordStep w i.val = w i := by
  simp [wordStep, i.isLt]

/-- The sum before position `t`, and the maximum up to and including it. -/
noncomputable def height (u : ℕ → ℝ) (t : ℕ) : ℝ := ∑ i ∈ Finset.range t, u i

noncomputable def peak (u : ℕ → ℝ) (t : ℕ) : ℝ :=
  (Finset.range (t + 1)).sup' ⟨0, by simp⟩ (height u)

noncomputable def record (u : ℕ → ℝ) (t : ℕ) : ℝ := max (height u (t + 1) - peak u t) 0

theorem height_congr {u v : ℕ → ℝ} {t : ℕ} (h : ∀ i < t, u i = v i) : height u t = height v t :=
  Finset.sum_congr rfl (fun i hi => h i (Finset.mem_range.mp hi))

theorem peak_congr {u v : ℕ → ℝ} {t : ℕ} (h : ∀ i < t, u i = v i) : peak u t = peak v t := by
  unfold peak
  apply Finset.sup'_congr _ rfl
  intro j hj
  apply height_congr
  have hj' := Finset.mem_range.mp hj
  exact fun i hi => h i (by omega)

theorem record_congr {u v : ℕ → ℝ} {t : ℕ} (h : ∀ i < t + 1, u i = v i) : record u t = record v t := by
  rw [record, record, height_congr h, peak_congr (fun i hi => h i (by omega))]

theorem height_le_peak (u : ℕ → ℝ) {i t : ℕ} (h : i ≤ t) : height u i ≤ peak u t :=
  Finset.le_sup' (s := Finset.range (t + 1)) (height u) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

theorem height_add (u : ℕ → ℝ) (i t : ℕ) :
    height u (i + t) = height u i + height (fun j => u (i + j)) t := by
  unfold height
  exact Finset.sum_range_add u i t

@[simp] theorem peak_zero (u : ℕ → ℝ) : peak u 0 = 0 := by simp [peak, height]

theorem peak_succ (u : ℕ → ℝ) (t : ℕ) : peak u (t + 1) = max (height u (t + 1)) (peak u t) := by
  unfold peak
  calc
    _ = (insert (t + 1) (Finset.range (t + 1))).sup' (Finset.insert_nonempty _ _) (height u) :=
      Finset.sup'_congr _ Finset.range_add_one (fun _ _ => rfl)
    _ = _ := Finset.sup'_insert _ _

theorem peak_eq_sum_records (u : ℕ → ℝ) (t : ℕ) :
    peak u t = ∑ i ∈ Finset.range t, record u i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [peak_succ, Finset.sum_range_succ, ← ih, record]
    rcases le_total (height u (t + 1)) (peak u t) with h | h
    · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h), add_zero]
    · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]
      ring

private theorem peak_cons (u : ℕ → ℝ) (t : ℕ) :
    peak u (t + 1) = max (u 0 + peak (fun j => u (j + 1)) t) 0 := by
  have hs (i : ℕ) : height u (i + 1) = u 0 + height (fun j => u (j + 1)) i := by
    rw [Nat.add_comm i 1, height_add]
    simp only [height, Finset.range_one, Finset.sum_singleton, Nat.add_comm 1]
  apply le_antisymm
  · apply Finset.sup'_le
    intro i hi
    have hi' := Finset.mem_range.mp hi
    cases i with
    | zero => simp [height]
    | succ j =>
      rw [hs]
      exact (add_le_add_left (height_le_peak _ (by omega : j ≤ t)) _).trans (le_max_left _ _)
  · apply max_le
    · rw [← le_sub_iff_add_le']
      apply Finset.sup'_le
      intro i hi
      have hi' := Finset.mem_range.mp hi
      apply le_sub_iff_add_le'.mpr
      rw [← hs]
      exact height_le_peak _ (by omega)
    · simpa [height] using height_le_peak u (Nat.zero_le (t + 1))

theorem peak_wordStep_eq_iidPeak {A : Type*} (x : A → ℝ) (n : ℕ) (w : Fin n → A) :
    peak (wordStep (fun j => x (w j))) n = iidPeak x n w := by
  induction n with
  | zero => simp [iidPeak]
  | succ n ih =>
    rw [peak_cons, iidPeak]
    have he : wordStep (fun j => x (w j)) 0 = x (w 0) := wordStep_val _ 0
    rw [he]
    congr 2
    rw [← ih (Fin.tail w)]
    apply peak_congr
    intro i hi
    simp [wordStep, Fin.tail, hi, show i + 1 < n + 1 by omega]

/-- Moving the start of a periodic word rotates the increments, preserving its
full-cycle sum. The endpoint-record identity is stated for the actual shifts. -/
theorem rotations_sum_records (u : ℕ → ℝ) (m : ℕ) (hm : 0 < m) :
    ∑ i ∈ Finset.range m, record (fun j => u ((i + j) % m)) (m - 1) = max (height u m) 0 := by
  let v := fun j => u (j % m)
  let H := height v
  have hm' : m - 1 + 1 = m := by omega
  have hperiod (j : ℕ) : v (m + j) = v j := by simp [v]
  have hheight (i : ℕ) : H (i + m) = H i + H m := by
    rw [Nat.add_comm i m]
    change height v (m + i) = height v i + height v m
    rw [height_add, add_comm]
    congr 1
    exact height_congr (fun j _ => hperiod j)
  have hrot : H m = height u m := height_congr (fun j hj => by simp [v, Nat.mod_eq_of_lt hj])
  have h := cyclic_record_sum H m hm (H m) hheight
  rw [← hrot, ← h]
  apply Finset.sum_congr rfl
  intro i _
  let r := fun j => v (i + j)
  change record r (m - 1) = max (H (i + m) - windowPeak H m hm i) 0
  rw [record, hm']
  have he : H (i + m) = H i + height r m := height_add v i m
  have hmax : windowPeak H m hm i = H i + peak r (m - 1) := by
    unfold windowPeak peak
    rw [Finset.add_sup']
    -- Both maxima use the range of the same length after simplifying the clock.
    exact Finset.sup'_congr _ (congrArg Finset.range hm'.symm) (fun j _ => height_add v i j)
  rw [he, hmax]
  congr 1
  ring

end BFAbsolute.Prefix
