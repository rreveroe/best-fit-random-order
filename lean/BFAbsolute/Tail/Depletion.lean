import BFAbsolute.Tail.FiniteEntropy
import BFAbsolute.Tail.PermutationMoments

namespace BFAbsolute.Tail

open scoped BigOperators

noncomputable section

variable {A C : Type*} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype C] [DecidableEq C]

/-- Role indicator on the physical population. -/
def categoryHit (role : A → C) (c : C) (i : A) : ℝ := if role i = c then 1 else 0

def populationLaw (role : A → C) (c : C) : ℝ := popMean (categoryHit role c)

def remainingLaw (S : Finset A) (role : A → C) (π : Equiv.Perm A) (c : C) : ℝ :=
  ((Fintype.card A : ℝ) * populationLaw role c - readSum S (categoryHit role c) π) /
    ((Fintype.card A : ℝ) - (S.card : ℝ))

omit [Fintype A] [DecidableEq A] [Nonempty A] [Fintype C] in
theorem categoryHit_nonneg (role : A → C) (c : C) (i : A) : 0 ≤ categoryHit role c i := by
  unfold categoryHit
  split <;> norm_num

omit [DecidableEq A] in
theorem populationLaw_isLaw (role : A → C) : IsLaw (populationLaw role) := by
  refine ⟨fun _ => Finset.expect_nonneg fun _ _ => categoryHit_nonneg _ _ _, ?_⟩
  change (∑ c : C, (𝔼 i : A, categoryHit role c i)) = 1
  rw [← Finset.expect_sum_comm]
  have h : (𝔼 _i : A, (1 : ℝ)) = 1 := Fintype.expect_const _
  refine (Finset.expect_congr rfl (fun i _ => ?_)).trans h
  simp [categoryHit]

omit [DecidableEq A] [Nonempty A] [Fintype C] in
private theorem card_mul_populationLaw (role : A → C) (c : C) :
    (Fintype.card A : ℝ) * populationLaw role c = ∑ i : A, categoryHit role c i :=
  Fintype.card_mul_expect (categoryHit role c)

omit [DecidableEq A] in
theorem remainingLaw_isLaw (S : Finset A) (role : A → C) (π : Equiv.Perm A) (hS : S.card < Fintype.card A) :
    IsLaw (remainingLaw S role π) := by
  have hp : 0 < (Fintype.card A : ℝ) - (S.card : ℝ) := sub_pos.mpr (by exact_mod_cast hS)
  refine ⟨fun c => div_nonneg ?_ hp.le, ?_⟩
  · rw [card_mul_populationLaw, ← Equiv.sum_comp π (categoryHit role c)]
    exact sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun i _ _ => categoryHit_nonneg role c (π i)))
  · have hsum : (∑ c : C, readSum S (categoryHit role c) π) = (S.card : ℝ) := by
      unfold readSum
      rw [Finset.sum_comm]
      simp [categoryHit]
    unfold remainingLaw
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, (populationLaw_isLaw role).2, hsum, mul_one]
    exact mul_inv_cancel₀ hp.ne'

omit [DecidableEq A] in
theorem remainingLaw_supported (S : Finset A) (role : A → C) (π : Equiv.Perm A) (hS : S.card < Fintype.card A) :
    SupportedBy (remainingLaw S role π) (populationLaw role) := by
  intro c hc
  by_contra! h
  have hzero : populationLaw role c = 0 := le_antisymm h ((populationLaw_isLaw role).1 c)
  have hsum : 0 ≤ readSum S (categoryHit role c) π := Finset.sum_nonneg fun i _ => categoryHit_nonneg role c (π i)
  have hp : 0 < (Fintype.card A : ℝ) - (S.card : ℝ) := sub_pos.mpr (by exact_mod_cast hS)
  unfold remainingLaw at hc
  rw [hzero, mul_zero, zero_sub] at hc
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsum) hp.le)) hc

omit [Fintype C] in
/-- The indicator variance in a fixed set of slots is hypergeometric, not binomial. -/
theorem category_count_variance (S : Finset A) (role : A → C) (c : C) (hN : 1 < Fintype.card A) :
    (𝔼 π : Equiv.Perm A, (readSum S (categoryHit role c) π - (S.card : ℝ) * populationLaw role c) ^ 2) =
      (S.card : ℝ) * (((Fintype.card A : ℝ) - (S.card : ℝ)) / ((Fintype.card A : ℝ) - 1)) *
        (populationLaw role c * (1 - populationLaw role c)) := by
  change (𝔼 π : Equiv.Perm A, (readSum S (categoryHit role c) π - (S.card : ℝ) * popMean (categoryHit role c)) ^ 2) = _
  rw [readSum_variance S (categoryHit role c) hN, popVar_eq]
  have he : popMean (fun i => categoryHit role c i ^ 2) = populationLaw role c := by
    apply Finset.expect_congr rfl
    intro i _
    unfold categoryHit
    split <;> norm_num
  rw [he]
  change _ * (populationLaw role c - populationLaw role c ^ 2) = _
  ring

omit [Fintype C] in
/-- A single supported category's contribution to the mean chi-squared debit. -/
theorem category_depletion (S : Finset A) (role : A → C) (c : C) (hN : 1 < Fintype.card A)
    (hS : S.card < Fintype.card A) (hc : 0 < populationLaw role c) :
    (𝔼 π : Equiv.Perm A, (remainingLaw S role π c - populationLaw role c) ^ 2 / populationLaw role c) =
      (S.card : ℝ) * (1 - populationLaw role c) /
        (((Fintype.card A : ℝ) - (S.card : ℝ)) * ((Fintype.card A : ℝ) - 1)) := by
  let N : ℝ := Fintype.card A
  let j : ℝ := S.card
  let p := populationLaw role c
  have hN' : 0 < N - 1 := sub_pos.mpr (by change (1 : ℝ) < (Fintype.card A : ℝ); exact_mod_cast hN)
  have hj : 0 < N - j := sub_pos.mpr (by change (S.card : ℝ) < (Fintype.card A : ℝ); exact_mod_cast hS)
  have he (π : Equiv.Perm A) : (remainingLaw S role π c - p) ^ 2 / p =
      ((readSum S (categoryHit role c) π - j * p) ^ 2) / ((N - j) ^ 2 * p) := by
    change ((N * p - readSum S (categoryHit role c) π) / (N - j) - p) ^ 2 / p = _
    field_simp [hj.ne', hc.ne']; ring
  rw [Finset.expect_congr rfl (fun π _ => he π), ← Finset.expect_div, category_count_variance S role c hN]
  change j * ((N - j) / (N - 1)) * (p * (1 - p)) / ((N - j) ^ 2 * p) = j * (1 - p) / ((N - j) * (N - 1))
  have hpos : p ≠ 0 := hc.ne'
  field_simp [hj.ne', hN'.ne', hpos]

omit [DecidableEq A] in
private theorem sum_category_support (role : A → C) :
    (∑ c : C with 0 < populationLaw role c, (1 - populationLaw role c)) =
      ((Finset.univ.filter fun c : C => 0 < populationLaw role c).card : ℝ) - 1 := by
  let S := Finset.univ.filter fun c : C => 0 < populationLaw role c
  have he : (∑ c ∈ S, populationLaw role c) = ∑ c : C, populationLaw role c := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro c _ hc
    have hn : ¬ 0 < populationLaw role c := fun h => hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact le_antisymm (le_of_not_gt hn) ((populationLaw_isLaw role).1 c)
  change (∑ c ∈ S, (1 - populationLaw role c)) = (S.card : ℝ) - 1
  rw [Finset.sum_sub_distrib, he, (populationLaw_isLaw role).2]
  simp

/-- Average per-history chi-squared loss on the actual uniformly shuffled
population, for an arbitrary deterministic set of previous slots. -/
theorem depletion_chiSquared (S : Finset A) (role : A → C) (hN : 1 < Fintype.card A)
    (hS : S.card < Fintype.card A) :
    (𝔼 π : Equiv.Perm A, chiSquared (remainingLaw S role π) (populationLaw role)) =
      (S.card : ℝ) * (((Finset.univ.filter fun c : C => 0 < populationLaw role c).card : ℝ) - 1) /
        (((Fintype.card A : ℝ) - (S.card : ℝ)) * ((Fintype.card A : ℝ) - 1)) := by
  let d : ℝ := ((Fintype.card A : ℝ) - (S.card : ℝ)) * ((Fintype.card A : ℝ) - 1)
  unfold chiSquared
  rw [Finset.expect_sum_comm]
  have he (c : C) : (𝔼 π : Equiv.Perm A, (remainingLaw S role π c - populationLaw role c) ^ 2 / populationLaw role c) =
      if 0 < populationLaw role c then (S.card : ℝ) * (1 - populationLaw role c) / d else 0 := by
    by_cases hc : 0 < populationLaw role c
    · rw [if_pos hc]
      exact category_depletion S role c hN hS hc
    · have hz : populationLaw role c = 0 := le_antisymm (le_of_not_gt hc) ((populationLaw_isLaw role).1 c)
      rw [if_neg hc, hz]
      simp
  let T := Finset.univ.filter fun c : C => 0 < populationLaw role c
  have hsum : ∑ c : C, (𝔼 π : Equiv.Perm A, (remainingLaw S role π c - populationLaw role c) ^ 2 / populationLaw role c) =
      ∑ c ∈ T, (S.card : ℝ) * (1 - populationLaw role c) / d := by
    dsimp only [T]
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun c _ => he c
  rw [hsum]
  have hsum' : (∑ c ∈ T, (S.card : ℝ) * (1 - populationLaw role c) / d) =
      (S.card : ℝ) * (∑ c ∈ T, (1 - populationLaw role c)) / d := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hsum']
  dsimp only [T, d]
  rw [sum_category_support]

/-- The expected one-step conditional KL cost is bounded by the same support
count, of at most five when the alphabet has six categories. -/
theorem depletion_entropy_le (S : Finset A) (role : A → C) (hN : 1 < Fintype.card A)
    (hS : S.card < Fintype.card A) :
    (𝔼 π : Equiv.Perm A, entropy (remainingLaw S role π) (populationLaw role)) ≤
      (S.card : ℝ) * ((Fintype.card C : ℝ) - 1) /
        (((Fintype.card A : ℝ) - (S.card : ℝ)) * ((Fintype.card A : ℝ) - 1)) := by
  calc
    _ ≤ 𝔼 π : Equiv.Perm A, chiSquared (remainingLaw S role π) (populationLaw role) :=
      Finset.expect_le_expect fun π _ => entropy_le_chiSquared _ _ (remainingLaw_isLaw S role π hS)
        (populationLaw_isLaw role) (remainingLaw_supported S role π hS)
    _ = _ := depletion_chiSquared S role hN hS
    _ ≤ _ := by
      have he : (((Finset.univ.filter fun c : C => 0 < populationLaw role c).card : ℕ) : ℝ) ≤ (Fintype.card C : ℝ) := by
        exact_mod_cast Finset.card_le_univ (Finset.univ.filter fun c : C => 0 < populationLaw role c)
      apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_right he 1) (Nat.cast_nonneg _))
      exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hS.le)) (sub_nonneg.mpr (by exact_mod_cast hN.le))

end

end BFAbsolute.Tail
