import BFShared.Pair
import BFShared.State
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Reusable pieces of Dósa–Sgall (ICALP 2014), §§2 and 4. -/

namespace BFAbsolute.DosaSgall

open BFShared
open scoped BigOperators

/-- Lemma 2.1(ii), for an already open destination. A newly opened destination
is handled by `BFShared.target_eq_none_iff`. -/
theorem rejects_other_of_target_load_le_half (I : Instance) (π : Order I) (j : Fin I.n)
    (i k : Fin (stateAfter I π j.val).length) (hik : i ≠ k)
    (ht : target (stateAfter I π j.val) (I.size (π j)) = some i)
    (hi : (stateAfter I π j.val).get i ≤ 1 / 2) :
    1 < (stateAfter I π j.val).get k + I.size (π j) := by
  have hp := pair_load_gt_one I π j.val j.isLt.le i k hik
  by_contra! hfit
  have hmax := ((target_eq_some_iff _ _ _).mp ht).2.1 k hfit
  linarith

/-- Clipping the usual bonus at 0.1 gives precisely the lower envelope needed
for the amortization, also for the modified bonuses of Definition 4.6. -/
noncomputable def bonusFloor (x : ℝ) : ℝ :=
  max 0 (min (1 / 10) ((3 / 5) * (x - 1 / 6)))

theorem bonusFloor_nonneg (x : ℝ) : 0 ≤ bonusFloor x := le_max_left _ _

private theorem bonusFloor_le_tenth (x : ℝ) : bonusFloor x ≤ 1 / 10 := by
  exact max_le (by norm_num) (min_le_left _ _)

/-- Definition 4.6's bonus, with the two exceptional labels supplied by the
normalized packing. The `d₀` branch writes `0.4 - (3/5)Δ` with `Δ = 1/2 - size a`. -/
noncomputable def modifiedBonus {α : Type*} [DecidableEq α] (size : α → ℝ)
    (d₀ f₁ : Option α) (a : α) : ℝ :=
  if d₀ = some a then 2 / 5 - (3 / 5) * (1 / 2 - size a)
  else if f₁ = some a then 1 / 10
  else if 1 / 2 < size a then 2 / 5
  else bonusFloor (size a)

/-- Definition 4.6 always provides the bonus envelope used in Lemma 2.2. -/
theorem bonusFloor_le_modifiedBonus {α : Type*} [DecidableEq α] (size : α → ℝ)
    (d₀ f₁ : Option α) (a : α) (ha : 0 ≤ size a) :
    bonusFloor (size a) ≤ modifiedBonus size d₀ f₁ a := by
  unfold modifiedBonus
  have h := bonusFloor_le_tenth (size a)
  split_ifs <;> linarith

/-- Lemma 2.2. The cap in the bonus floor matters at load exactly `2/3`:
in that case the result need not be strict. -/
theorem amortize_two (s c d b₁ b₂ : ℝ) (hs : 2 / 3 ≤ s)
    (hc : 1 < s + c) (hd : 1 < s + d)
    (hb₁ : bonusFloor c ≤ b₁) (hb₂ : bonusFloor d ≤ b₂) :
    1 ≤ (6 / 5) * s + b₁ + b₂ := by
  let q : ℝ := (3 / 5) * (5 / 6 - s)
  have hq (x : ℝ) (hx : 1 < s + x) : q ≤ bonusFloor x := by
    apply le_trans _ (le_max_right _ _)
    apply le_min <;> dsimp [q] <;> linarith
  have h₁ := (hq c hc).trans hb₁
  have h₂ := (hq d hd).trans hb₂
  dsimp [q] at h₁ h₂
  linarith

/-- The numerical/summation step of Lemma 4.10(i). The two distinct witnesses
must be in the successor bin after removal of exceptional labels. Their
refusals are inputs; establishing them from the normalized trace is Lemma 4.2(i). -/
theorem amortize_successor {α : Type*} [DecidableEq α] (size bonus : α → ℝ)
    (s : ℝ) (next exceptional : Finset α) (c d : α) (hcd : c ≠ d)
    (hc : c ∈ next \ exceptional) (hd : d ∈ next \ exceptional)
    (hs : 2 / 3 ≤ s) (hfc : 1 < s + size c) (hfd : 1 < s + size d)
    (hbonus : ∀ a ∈ next \ exceptional, bonusFloor (size a) ≤ bonus a) :
    1 ≤ (6 / 5) * s + ∑ a ∈ next \ exceptional, bonus a := by
  have htwo : {c, d} ⊆ next \ exceptional := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hc
    · exact hd
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := bonus) htwo
    (fun a ha _ => (bonusFloor_nonneg _).trans (hbonus a ha))
  rw [Finset.sum_pair hcd] at hsum
  have ham := amortize_two s (size c) (size d) (bonus c) (bonus d) hs hfc hfd
    (hbonus c hc) (hbonus d hd)
  linarith

/-- Pointwise coercion/floor bridge to the exact type in `Splice.Global`. -/
theorem nat_cap_iff_real_cap (b k : ℕ) :
    b ≤ (17 * k) / 10 ↔ (b : ℝ) ≤ (17 / 10 : ℝ) * (k : ℝ) := by
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 10)]
  rw [show (17 / 10 : ℝ) * (k : ℝ) = (17 * (k : ℝ)) / 10 by rw [div_mul_eq_mul_div]]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10)]
  exact_mod_cast (Iff.rfl : (b * 10 ≤ 17 * k) ↔ (b * 10 ≤ 17 * k))

/-- The residual equality and residue in Theorem 4.13, from the strict weight
estimate in Proposition 4.12. This is not the exclusion of that residue. -/
theorem residual_of_weight (b k : ℕ) (W : ℝ) (hbad : ¬ b ≤ (17 * k) / 10)
    (hlo : (b : ℝ) - 2 / 10 < W) (hhi : W ≤ (17 / 10 : ℝ) * (k : ℝ)) :
    10 * b = 17 * k + 1 ∧ k % 10 = 7 := by
  have habove := lt_of_not_ge (fun h => hbad ((nat_cap_iff_real_cap b k).mpr h))
  have h₁r : (17 : ℝ) * k < 10 * (b : ℝ) := by linarith
  have h₂r : (10 : ℝ) * b < 17 * (k : ℝ) + 2 := by linarith
  have h₁ : 17 * k < 10 * b := by exact_mod_cast h₁r
  have h₂ : 10 * b < 17 * k + 2 := by exact_mod_cast h₂r
  omega

/-- The strict final tenth of slack in Theorem 4.13 is sufficient. -/
theorem cap_of_strict_weight (b k : ℕ) (W : ℝ)
    (hlo : (b : ℝ) - 1 / 10 < W) (hhi : W ≤ (17 / 10 : ℝ) * (k : ℝ)) :
    b ≤ (17 * k) / 10 := by
  have hreal : (10 : ℝ) * b < 17 * (k : ℝ) + 1 := by linarith
  have hnat : 10 * b < 17 * k + 1 := by exact_mod_cast hreal
  omega

end BFAbsolute.DosaSgall
