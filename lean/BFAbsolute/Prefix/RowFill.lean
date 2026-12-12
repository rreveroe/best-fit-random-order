import BFAbsolute.Prefix.QuarterRows
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace BFAbsolute.Prefix

open BFAbsolute.Cut

noncomputable section

/-- Remove only positive increment mass, never more than is available. -/
def removalFraction (mass budget : ℝ) : ℝ := if mass ≤ budget then 1 else budget / mass

theorem removalFraction_bounds {m d : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d) :
    0 ≤ removalFraction m d ∧ removalFraction m d ≤ 1 := by
  by_cases h : m ≤ d
  · simp [removalFraction, h]
  · have hp : 0 < m := hd.trans_lt (lt_of_not_ge h)
    simp only [removalFraction, if_neg h]
    exact ⟨div_nonneg hd hm, (div_le_one hp).mpr (lt_of_not_ge h).le⟩

theorem removalFraction_mul_mass {m d : ℝ} (hd : 0 ≤ d) :
    removalFraction m d * m = min m d := by
  by_cases h : m ≤ d
  · simp [removalFraction, h]
  · have hp : 0 < m := hd.trans_lt (lt_of_not_ge h)
    rw [removalFraction, if_neg h, div_mul_cancel₀ _ hp.ne', min_eq_right (lt_of_not_ge h).le]

private theorem pos_mass_nonneg {α : Type*} (S : Finset α) (a : α → ℝ) :
    0 ≤ ∑ i ∈ S, posPart (a i) := Finset.sum_nonneg (fun _ _ => le_max_right _ _)

def rowDebit {α : Type*} (S : Finset α) (a : α → ℝ) (d : ℝ) (i : α) : ℝ :=
  removalFraction (∑ j ∈ S, posPart (a j)) d * posPart (a i)

theorem rowDebit_nonneg {α : Type*} (S : Finset α) (a : α → ℝ) {d : ℝ} (hd : 0 ≤ d) (i : α) :
    0 ≤ rowDebit S a d i :=
  mul_nonneg (removalFraction_bounds (pos_mass_nonneg S a) hd).1 (le_max_right _ _)

theorem rowDebit_sum {α : Type*} (S : Finset α) (a : α → ℝ) {d : ℝ} (hd : 0 ≤ d) :
    ∑ i ∈ S, rowDebit S a d i = min (∑ i ∈ S, posPart (a i)) d := by
  unfold rowDebit
  rw [← Finset.mul_sum, removalFraction_mul_mass hd]

private theorem pos_sub_neg (a : ℝ) : posPart a - negPart a = a := by
  rcases le_total 0 a with ha | ha
  · unfold posPart negPart
    rw [max_eq_left ha, max_eq_right (neg_nonpos.mpr ha), sub_zero]
  · unfold posPart negPart
    rw [max_eq_right ha, max_eq_left (neg_nonneg.mpr ha), zero_sub, neg_neg]

private theorem reduced_sq (a θ : ℝ) :
    (a - θ * posPart a) ^ 2 = ((1 - θ) * posPart a) ^ 2 + negPart a ^ 2 := by
  rcases le_total 0 a with ha | ha
  · unfold posPart negPart
    rw [max_eq_left ha, max_eq_right (neg_nonpos.mpr ha)]
    ring
  · unfold posPart negPart
    rw [max_eq_right ha, max_eq_left (neg_nonneg.mpr ha)]
    ring

/-- ABS-AUG-ROWS, filled row: reducing its positive mass by up to the row's
price deficit leaves real-label square mass at most a quarter. Any unused
budget will be charged to virtual coordinates, not to these labels. -/
theorem quarter_filled_row_squares {α : Type*} (S : Finset α) (x : α → ℝ)
    (hx : ∀ i ∈ S, 0 < x i) (hV : ∑ i ∈ S, x i ≤ 1) :
    let d := 3 / 2 - ∑ i ∈ S, price (1 / 4) (x i)
    let a := fun i => quarterIncrement (x i)
    ∑ i ∈ S, (a i - rowDebit S a d i) ^ 2 ≤ 1 / 4 := by
  intro d a
  let m := ∑ i ∈ S, posPart (a i)
  let θ := removalFraction m d
  have hd : 0 ≤ d := sub_nonneg.mpr (row_price_le_three_halves S x (1 / 4) le_rfl hx hV)
  have hm : 0 ≤ m := pos_mass_nonneg S a
  have hθ : 0 ≤ 1 - θ := sub_nonneg.mpr (removalFraction_bounds hm hd).2
  obtain ⟨hneg, hsq⟩ := quarter_neg_row S x hx hV
  have hsum : m - (∑ i ∈ S, negPart (a i)) ≤ d - 1 / 6 := by
    have he : m - (∑ i ∈ S, negPart (a i)) = ∑ i ∈ S, a i := by
      change (∑ i ∈ S, posPart (a i)) - (∑ i ∈ S, negPart (a i)) = _
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => pos_sub_neg (a i))
    rw [he]
    change (∑ i ∈ S, ((4 / 3 : ℝ) * x i - price (1 / 4) (x i))) ≤
      (3 / 2 - ∑ i ∈ S, price (1 / 4) (x i)) - 1 / 6
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith only [hV]
  let g := fun i => (1 - θ) * posPart (a i)
  have hg (i : α) : 0 ≤ g i := mul_nonneg hθ (le_max_right _ _)
  have hgm : ∑ i ∈ S, g i ≤ 1 / 3 := by
    change (∑ i ∈ S, (1 - θ) * posPart (a i)) ≤ _
    rw [← Finset.mul_sum]
    change (1 - θ) * m ≤ _
    rw [sub_mul, one_mul, removalFraction_mul_mass hd]
    by_cases h : m ≤ d
    · rw [min_eq_left h, sub_self]
      norm_num
    · rw [min_eq_right (lt_of_not_ge h).le]
      change (∑ i ∈ S, negPart (a i)) ≤ 1 / 2 at hneg
      linarith only [hneg, hsum]
  have hgp := Finset.sum_sq_le_sq_sum_of_nonneg (s := S) (fun i _ => hg i)
  have hgps : (∑ i ∈ S, g i) ^ 2 ≤ (1 / 3 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hg i) hgm 2
  have he : (∑ i ∈ S, (a i - rowDebit S a d i) ^ 2) =
      (∑ i ∈ S, g i ^ 2) + ∑ i ∈ S, negPart (a i) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => reduced_sq (a i) θ)
  rw [he]
  change (∑ i ∈ S, negPart (a i) ^ 2) ≤ 5 / 36 at hsq
  linarith only [hgp, hgps, hsq]

end

end BFAbsolute.Prefix
