import BFAbsolute.Prefix.Sampling

namespace BFAbsolute.Tail

open BFAbsolute.Prefix
open scoped BigOperators

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Mean and variance of a uniformly sampled population entry. -/
def popMean (g : A → ℝ) : ℝ := 𝔼 i : A, g i

def popVar (g : A → ℝ) : ℝ := 𝔼 i : A, (g i - popMean g) ^ 2

def readSum (S : Finset A) (g : A → ℝ) (π : Equiv.Perm A) : ℝ := ∑ j ∈ S, g (π j)

theorem readSum_mean (S : Finset A) (g : A → ℝ) :
    (𝔼 π : Equiv.Perm A, readSum S g π) = (S.card : ℝ) * popMean g := by
  unfold readSum popMean
  rw [Finset.expect_sum_comm]
  simp only [expect_perm_apply, Finset.sum_const, nsmul_eq_mul]

private theorem offdiag_same (g : A → ℝ) (i j b : A) (hij : i ≠ j) (hib : i ≠ b) :
    (𝔼 π : Equiv.Perm A, g (π i) * g (π j)) = 𝔼 π : Equiv.Perm A, g (π i) * g (π b) := by
  apply Fintype.expect_equiv (Equiv.mulRight (Equiv.swap b j))
  intro π
  change g (π i) * g (π j) = g (π (Equiv.swap b j i)) * g (π (Equiv.swap b j b))
  rw [Equiv.swap_apply_of_ne_of_ne hib hij, Equiv.swap_apply_left]

/-- A distinct second slot has the opposite centered covariance, divided by
`N-1`. This calculation is valid for any two fixed unequal slots. -/
theorem permutation_covariance {i j : A} (hij : i ≠ j) (g : A → ℝ)
    (hzero : (∑ a, g a) = 0) (hN : 1 < Fintype.card A) :
    (𝔼 π : Equiv.Perm A, g (π i) * g (π j)) = -(𝔼 a : A, g a ^ 2) / ((Fintype.card A : ℝ) - 1) := by
  let U := (Finset.univ : Finset A).erase i
  let C := (𝔼 π : Equiv.Perm A, g (π i) * g (π j))
  let V := (𝔼 a : A, g a ^ 2)
  have hU : (U.card : ℝ) = (Fintype.card A : ℝ) - 1 := by
    dsimp only [U]
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Nat.cast_sub (by omega), Nat.cast_one]
  have hmean (b : A) (hb : b ∈ U) : (𝔼 π : Equiv.Perm A, g (π i) * g (π b)) = C :=
    (offdiag_same g i j b hij (Finset.mem_erase.mp hb).1.symm).symm
  have hprod : (U.card : ℝ) * C = -V := by
    calc
      _ = ∑ _b ∈ U, C := by simp [nsmul_eq_mul]
      _ = ∑ b ∈ U, (𝔼 π : Equiv.Perm A, g (π i) * g (π b)) := Finset.sum_congr rfl fun b hb => (hmean b hb).symm
      _ = (𝔼 π : Equiv.Perm A, ∑ b ∈ U, g (π i) * g (π b)) := (Finset.expect_sum_comm _ _ _).symm
      _ = (𝔼 π : Equiv.Perm A, -(g (π i) ^ 2)) := by
        apply Finset.expect_congr rfl
        intro π _
        have hsum : (∑ b ∈ U, g (π b)) + g (π i) = 0 := by
          dsimp only [U]
          rw [Finset.sum_erase_add _ _ (Finset.mem_univ i)]
          exact (Equiv.sum_comp π g).trans hzero
        rw [← Finset.mul_sum, show (∑ b ∈ U, g (π b)) = -g (π i) by linarith only [hsum]]
        ring
      _ = _ := by
        rw [Finset.expect_neg_distrib, expect_perm_apply i (fun a => g a ^ 2)]
  have hpos : 0 < (Fintype.card A : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hN)
  apply (eq_div_iff hpos.ne').mpr
  rw [← hU, mul_comm]
  exact hprod

omit [Fintype A] [DecidableEq A] in
private theorem readSum_sq_expand (S : Finset A) (g : A → ℝ) (π : Equiv.Perm A) :
    readSum S g π ^ 2 = ∑ i ∈ S, ∑ j ∈ S, g (π i) * g (π j) := by
  simp only [readSum, pow_two, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- Exact finite-population correction for the centered sum on any fixed set
of slots, including a fixed suffix and a window with no special endpoints. -/
theorem readSum_variance (S : Finset A) (g : A → ℝ) (hN : 1 < Fintype.card A) :
    (𝔼 π : Equiv.Perm A, (readSum S g π - (S.card : ℝ) * popMean g) ^ 2) =
      (S.card : ℝ) * (((Fintype.card A : ℝ) - (S.card : ℝ)) / ((Fintype.card A : ℝ) - 1)) * popVar g := by
  classical
  let c := popMean g
  let z := fun a => g a - c
  let v := popVar g
  let N : ℝ := Fintype.card A
  let s : ℝ := S.card
  have hN' : (1 : ℝ) < N := by change (1 : ℝ) < (Fintype.card A : ℝ); exact_mod_cast hN
  have hzero : (∑ a, z a) = 0 := by
    have h := Fintype.card_mul_expect (ι := A) g
    change (Fintype.card A : ℝ) * c = _ at h
    simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h, sub_self]
  have hcent (π : Equiv.Perm A) : readSum S g π - s * c = readSum S z π := by
    simp [readSum, z, Finset.sum_sub_distrib, nsmul_eq_mul, s]
  have hV : (𝔼 a : A, z a ^ 2) = v := rfl
  have hterm (i : A) (hi : i ∈ S) : (∑ j ∈ S, (𝔼 π : Equiv.Perm A, z (π i) * z (π j))) =
      v + (s - 1) * (-v / (N - 1)) := by
    let F (j : A) := (𝔼 π : Equiv.Perm A, z (π i) * z (π j))
    change (∑ j ∈ S, F j) = _
    rw [← Finset.sum_erase_add S F hi]
    have hf : F i = v := by
      change (𝔼 π : Equiv.Perm A, z (π i) * z (π i)) = v
      simp only [← pow_two]
      exact (expect_perm_apply i (fun a => z a ^ 2)).trans hV
    rw [hf]
    have hS : (↑((S.erase i).card) : ℝ) = s - 1 := by
      have hp : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, hi⟩
      rw [Finset.card_erase_of_mem hi, Nat.cast_sub hp, Nat.cast_one]
    have he : (∑ j ∈ S.erase i, F j) = (↑((S.erase i).card) : ℝ) * (-v / (N - 1)) := by
      calc
        _ = ∑ _j ∈ S.erase i, (-v / (N - 1)) := by
          apply Finset.sum_congr rfl
          intro j hj
          exact permutation_covariance (Finset.mem_erase.mp hj).1.symm z hzero hN
        _ = _ := by simp [nsmul_eq_mul]
    rw [he, hS, add_comm]
  change (𝔼 π : Equiv.Perm A, (readSum S g π - s * c) ^ 2) = s * ((N - s) / (N - 1)) * v
  simp_rw [hcent, readSum_sq_expand, Finset.expect_sum_comm]
  calc
    _ = ∑ _i ∈ S, (v + (s - 1) * (-v / (N - 1))) := Finset.sum_congr rfl hterm
    _ = s * (v + (s - 1) * (-v / (N - 1))) := by simp only [Finset.sum_const, nsmul_eq_mul, s]
    _ = _ := by
      field_simp [(sub_pos.mpr hN').ne']; ring

omit [DecidableEq A] in
theorem popMean_add_const [Nonempty A] (g : A → ℝ) (a : ℝ) :
    popMean (fun i => a + g i) = a + popMean g := by
  unfold popMean
  rw [Finset.expect_add_distrib]
  exact congrArg (fun x => x + (𝔼 i : A, g i)) (Fintype.expect_const a)

omit [DecidableEq A] in
theorem popVar_add_const [Nonempty A] (g : A → ℝ) (a : ℝ) :
    popVar (fun i => a + g i) = popVar g := by
  unfold popVar
  rw [popMean_add_const]
  apply Finset.expect_congr rfl
  intro i _
  ring

omit [DecidableEq A] in
theorem popVar_eq [Nonempty A] (g : A → ℝ) :
    popVar g = popMean (fun i => g i ^ 2) - popMean g ^ 2 := by
  let c := popMean g
  have he (i : A) : (g i - c) ^ 2 = g i ^ 2 - (2 * c) * g i + c ^ 2 := by ring
  change (𝔼 i : A, (g i - c) ^ 2) = (𝔼 i : A, g i ^ 2) - c ^ 2
  have hc : (𝔼 _i : A, c ^ 2) = c ^ 2 := Fintype.expect_const _
  rw [Finset.expect_congr rfl (fun i _ => he i), Finset.expect_add_distrib, Finset.expect_sub_distrib,
    ← Finset.mul_expect Finset.univ g (2 * c), hc]
  change _ - (2 * c) * c + c ^ 2 = _
  ring

end

end BFAbsolute.Tail
