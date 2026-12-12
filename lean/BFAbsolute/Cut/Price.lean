import BFShared
import Mathlib.Tactic.Linarith

namespace BFAbsolute.Cut

open BFShared

/-- Twice the price, preserving the exact equalities at the two thresholds. -/
noncomputable def priceUnits (q x : ℝ) : ℕ :=
  if x ≤ q then 0 else if x ≤ 1 / 2 then 1 else 2

noncomputable def price (q x : ℝ) : ℝ := (priceUnits q x : ℝ) / 2

noncomputable def totalPrice (I : Instance) (q : ℝ) : ℝ := ∑ i : Label I, price q (I.size i)

private theorem units_lt_volume (q x : ℝ) (hq : 1 / 4 ≤ q) (hx : 0 < x) :
    (priceUnits q x : ℝ) < 4 * x := by
  unfold priceUnits
  split_ifs with hd hm <;> (try push_neg at *) <;> norm_num at * <;> linarith

/-- The quarter threshold suffices for the row price bound; the third threshold
is kept separate in every later cut and peak argument. -/
theorem row_units_le_three {α : Type*} (S : Finset α) (x : α → ℝ) (q : ℝ)
    (hq : 1 / 4 ≤ q) (hx : ∀ i ∈ S, 0 < x i) (hV : ∑ i ∈ S, x i ≤ 1) :
    ∑ i ∈ S, priceUnits q (x i) ≤ 3 := by
  by_cases h : S.Nonempty
  · obtain ⟨a, ha⟩ := h
    have hsum := Finset.sum_lt_sum (s := S)
      (fun i hi => (units_lt_volume q (x i) hq (hx i hi)).le)
      ⟨a, ha, units_lt_volume q (x a) hq (hx a ha)⟩
    rw [← Finset.mul_sum, ← Nat.cast_sum] at hsum
    have hlt : (↑(∑ i ∈ S, priceUnits q (x i)) : ℝ) < 4 := by linarith
    have hnat : (∑ i ∈ S, priceUnits q (x i)) < 4 := by exact_mod_cast hlt
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp

theorem row_price_le_three_halves {α : Type*} (S : Finset α) (x : α → ℝ) (q : ℝ)
    (hq : 1 / 4 ≤ q) (hx : ∀ i ∈ S, 0 < x i) (hV : ∑ i ∈ S, x i ≤ 1) :
    ∑ i ∈ S, price q (x i) ≤ 3 / 2 := by
  have h : (↑(∑ i ∈ S, priceUnits q (x i)) : ℝ) ≤ 3 := by
    exact_mod_cast row_units_le_three S x q hq hx hV
  have he : (∑ i ∈ S, price q (x i)) = (↑(∑ i ∈ S, priceUnits q (x i)) : ℝ) / 2 := by
    simp only [price, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  rw [he]
  linarith

theorem totalPrice_le (I : Instance) (q : ℝ) (hq : 1 / 4 ≤ q) :
    totalPrice I q ≤ (3 / 2) * (opt I : ℝ) := by
  obtain ⟨f, hf⟩ := (opt_spec I).2.1
  unfold totalPrice
  rw [← Finset.sum_fiberwise Finset.univ f (fun i => price q (I.size i))]
  calc
    ∑ j, ∑ i with f i = j, price q (I.size i) ≤ ∑ _ : Fin (opt I), (3 / 2 : ℝ) :=
      Finset.sum_le_sum fun j _ => row_price_le_three_halves _ I.size q hq (fun i _ => I.size_pos i) (hf j)
    _ = (3 / 2) * (opt I : ℝ) := by simp [mul_comm]

/-- Full-price rows have either one large and one medium, or exactly three media.
The second class is ruled out separately under third pricing by capacity. -/
theorem full_row_types {α : Type*} (S : Finset α) (x : α → ℝ) (q : ℝ)
    (hq : q ≤ 1 / 2) (h : ∑ i ∈ S, priceUnits q (x i) = 3) :
    let l := (S.filter fun i => 1 / 2 < x i).card
    let m := (S.filter fun i => q < x i ∧ x i ≤ 1 / 2).card
    (l = 1 ∧ m = 1) ∨ (l = 0 ∧ m = 3) := by
  let L := S.filter fun i => 1 / 2 < x i
  let M := S.filter fun i => q < x i ∧ x i ≤ 1 / 2
  change (L.card = 1 ∧ M.card = 1) ∨ (L.card = 0 ∧ M.card = 3)
  have hdec (z : ℝ) : priceUnits q z = (if 1 / 2 < z then (2 : ℕ) else 0) +
      (if q < z ∧ z ≤ 1 / 2 then (1 : ℕ) else 0) := by
    by_cases hz : z ≤ q
    · rw [priceUnits, if_pos hz, if_neg (not_lt_of_ge (hz.trans hq)),
        if_neg (fun h' => (not_lt_of_ge hz) h'.1)]
    · by_cases hm : z ≤ 1 / 2
      · rw [priceUnits, if_neg hz, if_pos hm, if_neg (not_lt_of_ge hm), if_pos ⟨lt_of_not_ge hz, hm⟩]
      · rw [priceUnits, if_neg hz, if_neg hm, if_pos (lt_of_not_ge hm), if_neg (fun h' => hm h'.2)]
  have hl : (∑ i ∈ S, if 1 / 2 < x i then (2 : ℕ) else 0) = L.card * 2 := by
    rw [← Finset.sum_filter, Finset.sum_const]
    rfl
  have hm : (∑ i ∈ S, if q < x i ∧ x i ≤ 1 / 2 then (1 : ℕ) else 0) = M.card := by
    rw [← Finset.sum_filter, Finset.sum_const]
    simp [M]
  simp only [hdec, Finset.sum_add_distrib, hl, hm] at h
  omega

end BFAbsolute.Cut
