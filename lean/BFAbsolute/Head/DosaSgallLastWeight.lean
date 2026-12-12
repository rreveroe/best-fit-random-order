import BFAbsolute.Head.DosaSgall
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace BFAbsolute.DosaSgall

open scoped BigOperators

private theorem bonusFloor_mono : Monotone bonusFloor := by
  intro a b h
  unfold bonusFloor
  exact max_le_max_left _ (min_le_min_left _ (by linarith only [h]))

private theorem bonusFloor_between (u : ℝ) (hu : 1 / 6 ≤ u) (hv : u ≤ 1 / 3) :
    bonusFloor u = (3 / 5 : ℝ) * (u - 1 / 6) := by
  unfold bonusFloor
  rw [min_eq_right (by linarith only [hv]), max_eq_right (by linarith only [hu])]

private theorem bonusFloor_at_third : bonusFloor (1 / 3) = 1 / 10 := by
  rw [bonusFloor_between _ (by norm_num) (by norm_num)]
  norm_num

private theorem bonusFloor_at_offset (x : ℝ) (hx : 0 ≤ x) (hX : x ≤ 1 / 6) :
    bonusFloor ((1 / 6 : ℝ) + x) = (3 / 5 : ℝ) * x := by
  rw [bonusFloor_between _ (by linarith only [hx]) (by linarith only [hX])]
  ring

/-- D.1(A): one paid item of size at least a third, and another refused by
a predecessor of load `5/6-y`, give the stronger charge for the light final
bin argument. No hypothesis identifying those two items is discharged here. -/
theorem last_weight_charge_large_middle {x y c d b₁ b₂ : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1 / 6)
    (hc : 1 / 3 ≤ c) (hd : 1 / 6 + y ≤ d)
    (h₁ : bonusFloor c ≤ b₁) (h₂ : bonusFloor d ≤ b₂) :
    1 + (3 / 5) * x ≤ (6 / 5) * (5 / 6 - y) + b₁ + b₂ := by
  have hc' := (bonusFloor_mono hc).trans h₁
  have hd' := (bonusFloor_mono hd).trans h₂
  rw [bonusFloor_at_third] at hc'
  rw [bonusFloor_at_offset _ hy (by linarith only [hx, hxy])] at hd'
  linarith only [hc', hd', hxy]

/-- D.1(B): two refunded predecessor refusals and a third medium of size
at least `1/6+x`. The three bonus positions must be supplied separately. -/
theorem last_weight_charge_three {x y a b c A B C : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1 / 6)
    (ha : 1 / 6 + y ≤ a) (hb : 1 / 6 + y ≤ b) (hc : 1 / 6 + x ≤ c)
    (hA : bonusFloor a ≤ A) (hB : bonusFloor b ≤ B) (hC : bonusFloor c ≤ C) :
    1 + (3 / 5) * x ≤ (6 / 5) * (5 / 6 - y) + A + B + C := by
  have ha' := (bonusFloor_mono ha).trans hA
  have hb' := (bonusFloor_mono hb).trans hB
  have hc' := (bonusFloor_mono hc).trans hC
  have hy' := bonusFloor_at_offset _ hy (by linarith only [hx, hxy])
  rw [hy'] at ha' hb'
  rw [bonusFloor_at_offset _ hx (by linarith only [hy, hxy])] at hc'
  linarith only [ha', hb', hc']

/-- D.1(C): the reward of a rank-four successor, given its two separate
refusals and its pair with combined size at least `1/3+x/2`. -/
theorem last_weight_charge_four {x y a b c d A B C D : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1 / 6)
    (ha : 1 / 6 + y ≤ a) (hb : 1 / 6 + y ≤ b)
    (hc₁ : 1 / 6 ≤ c) (hc₂ : c ≤ 1 / 3) (hd₁ : 1 / 6 ≤ d) (hd₂ : d ≤ 1 / 3)
    (hcd : 1 / 3 + x / 2 ≤ c + d)
    (hA : bonusFloor a ≤ A) (hB : bonusFloor b ≤ B) (hC : bonusFloor c ≤ C) (hD : bonusFloor d ≤ D) :
    1 + (3 / 10) * x ≤ (6 / 5) * (5 / 6 - y) + A + B + C + D := by
  have ha' := (bonusFloor_mono ha).trans hA
  have hb' := (bonusFloor_mono hb).trans hB
  have hy' := bonusFloor_at_offset _ hy (by linarith only [hx, hxy])
  rw [hy'] at ha' hb'
  rw [bonusFloor_between _ hc₁ hc₂] at hC
  rw [bonusFloor_between _ hd₁ hd₂] at hD
  linarith only [ha', hb', hC, hD, hcd]

private theorem paid_subset_le {α : Type*} [DecidableEq α] (size bonus : α → ℝ) (T R : Finset α)
    (hsub : T ⊆ R) (hbonus : ∀ a ∈ R, bonusFloor (size a) ≤ bonus a) :
    (∑ a ∈ T, bonus a) ≤ ∑ a ∈ R, bonus a :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a ha _ => (bonusFloor_nonneg _).trans (hbonus a ha))

/-- D.1 applied to a concrete paid receipt set: two distinct paid labels of
Case A suffice for the stronger edge charge. -/
theorem last_charge_paid_pair {α : Type*} [DecidableEq α]
    (size bonus : α → ℝ) (R : Finset α) (c d : α)
    (hcR : c ∈ R) (hdR : d ∈ R) (hneq : c ≠ d) (hbonus : ∀ a ∈ R, bonusFloor (size a) ≤ bonus a)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1 / 6)
    (hc : 1 / 3 ≤ size c) (hd : 1 / 6 + y ≤ size d) :
    1 + (3 / 5) * x ≤ (6 / 5) * (5 / 6 - y) + ∑ a ∈ R, bonus a := by
  have hS : ({c, d} : Finset α) ⊆ R := Finset.insert_subset_iff.mpr ⟨hcR, Finset.singleton_subset_iff.mpr hdR⟩
  have hs := paid_subset_le size bonus {c, d} R hS hbonus
  rw [Finset.sum_pair hneq] at hs
  have h := last_weight_charge_large_middle hx hy hxy hc hd (hbonus c hcR) (hbonus d hdR)
  linarith only [hs, h]

/-- For D.1(B), either the three medium contributions fill the bin to
`2/3+x`, or their separate `3/4` bound already suffices. -/
theorem last_three_has_offset {x a b c : ℝ}
    (hx : x ≤ 1 / 12) (h : 2 / 3 + x ≤ a + b + c ∨ 3 / 4 ≤ a + b + c) :
    1 / 6 + x ≤ a ∨ 1 / 6 + x ≤ b ∨ 1 / 6 + x ≤ c := by
  by_contra! hn
  rcases h with h | h <;> linarith only [hx, h, hn.1, hn.2.1, hn.2.2]

/-- If the four medium labels account for load `2/3+x`, then a pair does
reach the required combined size. It suffices to compare two disjoint pairs. -/
theorem last_four_has_pair {x a b c d : ℝ}
    (h : 2 / 3 + x ≤ a + b + c + d) :
    1 / 3 + x / 2 ≤ a + b ∨ 1 / 3 + x / 2 ≤ c + d := by
  by_contra! hn
  linarith only [h, hn.1, hn.2]

/-- D.2 summation: each edge pays at least one, with bonuses on the disjoint
nonexceptional rank sets. The endpoint accounts for the two-item light bin.
Only the algebraic aggregation, not how to identify those rank sets. -/
theorem light_last_weight_sum {α : Type*} [DecidableEq α] (edges G23 G4 : Finset α)
    (h23 : G23 ⊆ edges) (h4 : G4 ⊆ edges) (x last : ℝ) (charge : α → ℝ)
    (hlast : 4 / 5 - (12 / 5) * x ≤ last)
    (hcharge : ∀ a ∈ edges, (1 : ℝ) + (if a ∈ G23 then (3 / 5) * x else 0) +
      (if a ∈ G4 then (3 / 10) * x else 0) ≤ charge a) :
    ((edges.card : ℝ) + 1) - 1 / 5 + ((3 / 10 : ℝ) * (2 * (G23.card : ℝ) + G4.card) - 12 / 5) * x ≤
      last + ∑ a ∈ edges, charge a := by
  have hs := Finset.sum_le_sum hcharge
  have he23 : edges.filter (fun a => a ∈ G23) = G23 := by ext a; exact Finset.mem_filter.trans (and_iff_right_of_imp (fun ha => h23 ha))
  have he4 : edges.filter (fun a => a ∈ G4) = G4 := by
    ext a; exact Finset.mem_filter.trans (and_iff_right_of_imp (fun ha => h4 ha))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    he23, he4] at hs
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hs
  linarith only [hs, hlast]

/-- The numeric thresholds `α≥4` and `α≥8` in Lemma D.2. -/
theorem light_last_thresholds (ρ α x W : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1 / 12)
    (hw : ρ - 1 / 5 + ((3 / 10) * α - 12 / 5) * x ≤ W) :
    (4 ≤ α → ρ - 3 / 10 ≤ W) ∧ (8 ≤ α → ρ - 1 / 5 ≤ W) := by
  constructor
  · intro ha
    have hd : -(6 / 5 : ℝ) ≤ (3 / 10) * α - 12 / 5 := by linarith only [ha]
    have hg := mul_le_mul_of_nonneg_right hd hx
    linarith only [hw, hg, hx']
  · intro ha
    have hd : 0 ≤ (3 / 10 : ℝ) * α - 12 / 5 := by linarith only [ha]
    linarith only [hw, mul_nonneg hd hx]

end BFAbsolute.DosaSgall
