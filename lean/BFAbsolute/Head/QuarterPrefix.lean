import BFAbsolute.Prefix.RowFill

namespace BFAbsolute.Head

open BFAbsolute.Cut BFAbsolute.Prefix

local notation "pos" => BFAbsolute.Prefix.posPart
local notation "neg" => BFAbsolute.Prefix.negPart

private theorem pos_sub_neg (x : ℝ) : pos x - neg x = x := by
  rcases le_total 0 x with h | h
  · show max x 0 - max (-x) 0 = x
    rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · show max x 0 - max (-x) 0 = x
    rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

private theorem reduced_parts (x θ : ℝ) (hθ : θ ≤ 1) :
    pos (x - θ * pos x) = (1 - θ) * pos x ∧ neg (x - θ * pos x) = neg x := by
  rcases le_total 0 x with h | h
  · have hx : x - θ * x = (1 - θ) * x := by ring
    have hy : 0 ≤ (1 - θ) * x := mul_nonneg (sub_nonneg.mpr hθ) h
    change max (x - θ * max x 0) 0 = (1 - θ) * max x 0 ∧
      max (-(x - θ * max x 0)) 0 = max (-x) 0
    rw [max_eq_left h, hx, max_eq_left hy, max_eq_right (neg_nonpos.mpr hy),
      max_eq_right (neg_nonpos.mpr h)]
    exact ⟨rfl, rfl⟩
  · change max (x - θ * max x 0) 0 = (1 - θ) * max x 0 ∧
      max (-(x - θ * max x 0)) 0 = max (-x) 0
    simp only [max_eq_right h, mul_zero, sub_zero, and_self]

theorem quarter_raw_lower (x : ℝ) (hx : 0 ≤ x) : -(1 / 3 : ℝ) ≤ quarterIncrement x := by
  by_cases h₁ : x ≤ 1 / 4
  · rw [quarterIncrement, price, priceUnits, if_pos h₁]
    push_cast
    linarith
  · by_cases h₂ : x ≤ 1 / 2
    · rw [quarterIncrement, price, priceUnits, if_neg h₁, if_pos h₂]
      push_cast
      linarith only [not_le.mp h₁]
    · rw [quarterIncrement, price, priceUnits, if_neg h₁, if_neg h₂]
      push_cast
      linarith only [not_le.mp h₂]

/-- Fill a quarter-price row to unit volume and spend its entire unused price.
The two new coordinates are signed prefix increments; they are not BF items. -/
theorem quarter_filled_prefix_bounds {α : Type*} (s : Finset α) (x : α → ℝ)
    (hx : ∀ i ∈ s, 0 < x i) (hv : ∑ i ∈ s, x i ≤ 1) :
    let raw := fun i => quarterIncrement (x i)
    let fill := (4 / 3 : ℝ) * (1 - ∑ i ∈ s, x i)
    let budget := (3 / 2 : ℝ) - ∑ i ∈ s, price (1 / 4) (x i)
    ∃ debit : α → ℝ, ∃ debitFill unpaid : ℝ,
      (∀ i, 0 ≤ debit i) ∧ 0 ≤ debitFill ∧ debitFill ≤ fill ∧ 0 ≤ unpaid ∧ unpaid ≤ 1 / 6 ∧
      (∑ i ∈ s, debit i) + debitFill + unpaid = budget ∧
      (∑ i ∈ s, (raw i - debit i)) + (fill - debitFill) - unpaid = -(1 / 6 : ℝ) ∧
      (∀ i ∈ s, -(1 / 3 : ℝ) ≤ raw i - debit i) ∧
      (∑ i ∈ s, pos (raw i - debit i)) + (fill - debitFill) ≤ 1 / 3 := by
  intro raw fill budget
  have hf : 0 ≤ fill := mul_nonneg (by norm_num) (sub_nonneg.mpr hv)
  have hb : 0 ≤ budget := sub_nonneg.mpr (row_price_le_three_halves s x _ le_rfl hx hv)
  let m := (∑ i ∈ s, pos (raw i)) + fill
  let n := ∑ i ∈ s, neg (raw i)
  have hn : 0 ≤ n := Finset.sum_nonneg (fun i _ => le_max_right _ _)
  have hn' : n ≤ 1 / 2 := (BFAbsolute.Prefix.quarter_neg_row s x hx hv).1
  have hm : 0 ≤ m := add_nonneg (Finset.sum_nonneg (fun i _ => le_max_right _ _)) hf
  have hraw : (∑ i ∈ s, raw i) + fill = budget - 1 / 6 := by
    simp only [raw, quarterIncrement, Finset.sum_sub_distrib, ← Finset.mul_sum, fill, budget]
    ring
  have hmn : m - n = budget - 1 / 6 := by
    change (∑ i ∈ s, pos (raw i)) + fill - (∑ i ∈ s, neg (raw i)) = _
    rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
    simpa only [pos_sub_neg] using hraw
  let θ := removalFraction m budget
  obtain ⟨hθ, hθ'⟩ := removalFraction_bounds hm hb
  have hbudget : θ * m = min m budget := removalFraction_mul_mass hb
  let d := fun i => θ * pos (raw i)
  let a := θ * fill
  let u := budget - θ * m
  have ha : a ≤ fill := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hθ' hf
  have hsum : (∑ i ∈ s, d i) + a = θ * m := by
    simp only [d, a, ← Finset.mul_sum, m, mul_add]
  have hu : 0 ≤ u := by dsimp only [u]; rw [hbudget]; exact sub_nonneg.mpr (min_le_right _ _)
  have ht : n + u ≤ 1 / 2 := by
    dsimp only [u]
    rw [hbudget]
    rcases le_total m budget with h | h
    · rw [min_eq_left h]; linarith only [hmn]
    · rw [min_eq_right h]; linarith only [hn']
  have hu' : u ≤ 1 / 6 := by
    dsimp only [u]
    rw [hbudget]
    rcases le_total m budget with h | h
    · rw [min_eq_left h]; linarith only [hmn, hn]
    · rw [min_eq_right h]; linarith
  have hpay : (∑ i ∈ s, d i) + a + u = budget := by
    rw [hsum]; dsimp only [u]; ring
  have hz : (∑ i ∈ s, (raw i - d i)) + (fill - a) - u = -(1 / 6 : ℝ) := by
    rw [Finset.sum_sub_distrib]; linarith only [hpay, hraw]
  refine ⟨d, a, u, fun i => mul_nonneg hθ (le_max_right _ _), mul_nonneg hθ hf,
    ha, hu, hu', hpay, hz, ?_, ?_⟩
  · intro i hi
    rcases le_total 0 (raw i) with h | h
    · change -(1 / 3 : ℝ) ≤ raw i - θ * max (raw i) 0
      rw [max_eq_left h]
      have := mul_le_mul_of_nonneg_right hθ' h
      linarith
    · change -(1 / 3 : ℝ) ≤ raw i - θ * max (raw i) 0
      rw [max_eq_right h, mul_zero, sub_zero]
      exact quarter_raw_lower _ (hx i hi).le
  · have hnz : (∑ i ∈ s, neg (raw i - d i)) = n :=
      Finset.sum_congr rfl (fun i _ => (reduced_parts (raw i) θ hθ').2)
    have he : (∑ i ∈ s, pos (raw i - d i)) - n = ∑ i ∈ s, (raw i - d i) := by
      rw [← hnz, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => pos_sub_neg _
    linarith only [hz, he, ht]

end BFAbsolute.Head
