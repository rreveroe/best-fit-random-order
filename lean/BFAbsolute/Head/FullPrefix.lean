import BFAbsolute.Head.FullRows
import BFAbsolute.Prefix.QuarterRows

namespace BFAbsolute.Head

open BFAbsolute.Cut

local notation "pos" => BFAbsolute.Prefix.posPart

/-- At full third price, filling the unused volume by a nonnegative signed
coordinate gives three explicit row bounds used by the finite-scale comparison.
This coordinate is only part of the prefix comparison, not an added BF item. -/
theorem full_third_prefix_bounds {α : Type*} [DecidableEq α] (s : Finset α) (x : α → ℝ)
    (hx : ∀ i ∈ s, 0 < x i) (hv : ∑ i ∈ s, x i ≤ 1)
    (hp : ∑ i ∈ s, priceUnits (1 / 3) (x i) = 3)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 3 / 2) :
    let y : α → ℝ := fun i => r * x i - price (1 / 3) (x i)
    let f := r * (1 - ∑ i ∈ s, x i)
    0 ≤ f ∧ r / 2 - 1 ≤ f ∧
      (∑ i ∈ s, y i) + f = r - 3 / 2 ∧
      (∀ i ∈ s, r / 2 - 1 ≤ y i) ∧
      (∑ i ∈ s, pos (y i)) + f ≤ r / 6 := by
  intro y f
  obtain ⟨l, hls, m, hms, hlm, hl, hlu, hm, hmu, hres⟩ := full_third_row s x hx hv hp
  let T := (s.erase l).erase m
  have hm' : m ∈ s.erase l := Finset.mem_erase.mpr ⟨hlm.symm, hms⟩
  have hT (i : α) (hi : i ∈ T) : i ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)
  have hd (i : α) (hi : i ∈ T) : x i ≤ 1 / 3 := by
    have hsum : x i ≤ ∑ j ∈ T, x j := Finset.single_le_sum (fun j hj => (hx j (hT j hj)).le) hi
    linarith only [hsum, hres]
  have hpriceL : price (1 / 3) (x l) = 1 := by
    have hld : ¬ x l ≤ (1 / 3 : ℝ) := by linarith only [hl]
    rw [price, priceUnits, if_neg hld, if_neg (not_le.mpr hl)]
    norm_num
  have hpriceM : price (1 / 3) (x m) = 1 / 2 := by
    rw [price, priceUnits, if_neg (not_le.mpr hm), if_pos hmu]
    norm_num
  have hpriceD (i : α) (hi : i ∈ T) : price (1 / 3) (x i) = 0 := by
    rw [price, priceUnits, if_pos (hd i hi)]
    norm_num
  have hyL : y l = r * x l - 1 := by dsimp only [y]; rw [hpriceL]
  have hyM : y m = r * x m - 1 / 2 := by dsimp only [y]; rw [hpriceM]
  have hyD (i : α) (hi : i ∈ T) : y i = r * x i := by dsimp only [y]; rw [hpriceD i hi, sub_zero]
  have hf : 0 ≤ f := mul_nonneg hr (sub_nonneg.mpr hv)
  refine ⟨hf, by linarith only [hr', hf], ?_, ?_, ?_⟩
  · have hprice : (∑ i ∈ s, price (1 / 3) (x i)) = 3 / 2 := by
      have hp' : (∑ i ∈ s, (priceUnits (1 / 3) (x i) : ℝ)) = 3 := by exact_mod_cast hp
      simp only [div_eq_mul_inv] at hp'
      simp only [price, div_eq_mul_inv, ← Finset.sum_mul]
      rw [hp']
    simp only [y, Finset.sum_sub_distrib, ← Finset.mul_sum, hprice, f]
    ring
  · intro i hi
    by_cases hil : i = l
    · subst i
      rw [hyL]
      have := mul_le_mul_of_nonneg_left hl.le hr
      linarith
    by_cases him : i = m
    · subst i
      rw [hyM]
      have := mul_le_mul_of_nonneg_left hm.le hr
      linarith
    · have hit : i ∈ T := Finset.mem_erase.mpr ⟨him, Finset.mem_erase.mpr ⟨hil, hi⟩⟩
      rw [hyD i hit]
      linarith only [mul_nonneg hr (hx i hi).le, hr']
  · have hyLnp : y l ≤ 0 := by
      rw [hyL]
      have h₁ := mul_le_mul_of_nonneg_left hlu.le hr
      linarith only [h₁, hr']
    have hTsum : (∑ i ∈ T, pos (y i)) = r * ∑ i ∈ T, x i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hyD i hi, BFAbsolute.Prefix.posPart, max_eq_left (mul_nonneg hr (hx i (hT i hi)).le)]
    have hPsum : (∑ i ∈ s, pos (y i)) = r * (∑ i ∈ T, x i) + pos (y m) := by
      have h := Finset.sum_erase_add s (fun i => pos (y i)) hls
      have h' := Finset.sum_erase_add (s.erase l) (fun i => pos (y i)) hm'
      change (∑ i ∈ T, pos (y i)) + pos (y m) = _ at h'
      rw [hTsum] at h'
      rw [← h, ← h']
      change _ + pos (y l) = _
      rw [show pos (y l) = 0 from max_eq_right hyLnp, add_zero]
    have hsum : (∑ i ∈ T, x i) + x m + x l = ∑ i ∈ s, x i := by
      rw [show T = _ by rfl, Finset.sum_erase_add _ _ hm', Finset.sum_erase_add _ _ hls]
    rw [hPsum, hyM, BFAbsolute.Prefix.posPart]
    change r * (∑ i ∈ T, x i) + max (r * x m - 1 / 2) 0 +
      r * (1 - ∑ i ∈ s, x i) ≤ r / 6
    rw [← hsum]
    rcases le_total (r * x m - 1 / 2) 0 with hneg | hpos
    · rw [max_eq_right hneg]
      have h₁ := mul_le_mul_of_nonneg_left hl.le hr
      have h₂ := mul_le_mul_of_nonneg_left hm.le hr
      linarith only [h₁, h₂]
    · rw [max_eq_left hpos]
      have h₁ := mul_le_mul_of_nonneg_left hl.le hr
      linarith only [h₁, hr']

end BFAbsolute.Head
