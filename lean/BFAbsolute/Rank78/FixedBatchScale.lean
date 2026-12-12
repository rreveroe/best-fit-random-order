import BFAbsolute.Rank78.FixedBatchCut
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp

namespace BFAbsolute.Rank78.FixedBatch

open BFShared

noncomputable section

/-- Fixed-scale profile of the augmented weights with a truncated batch bonus. -/
def scaledWeight {n : ℕ} (s β : ℝ) (w : Fin n → ℝ) (A : Finset (Fin n)) (i : Fin n) : ℝ :=
  s*w i + if i ∈ A then β else 0

theorem scale_coefficients {k : ℕ} (hk : 78 ≤ k) :
    let s := (78:ℝ)/k
    let J := batchSize k
    let β := (39:ℝ)/J
    0 < s ∧ s ≤ 1 ∧ s*k = 78 ∧ 0 ≤ β ∧ β*J = 39 ∧ β ≤ 3*s ∧ 13 ≤ s*J ∧ β ≤ 3 := by
  dsimp only
  let J := batchSize k
  let s := (78:ℝ)/k
  let β := (39:ℝ)/J
  have hk' : (78 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith only [hk']
  have hj0 : (0:ℝ) < J := by exact_mod_cast batchSize_pos hk
  have hJ : (k:ℝ) ≤ 6*(J:ℝ) := by
    have h : k ≤ 6*J := by dsimp [J,batchSize]; omega
    exact_mod_cast h
  have hs0 : 0 < s := div_pos (by norm_num) hk0
  have hs1 : s ≤ 1 := (div_le_one hk0).2 hk'
  have hsk : s*k = 78 := div_mul_cancel₀ _ hk0.ne'
  have hb0 : 0 ≤ β := div_nonneg (by norm_num) hj0.le
  have hbJ : β*J = 39 := div_mul_cancel₀ _ hj0.ne'
  have hsJ : 13 ≤ s*J := by
    have hm := mul_le_mul_of_nonneg_left hJ hs0.le
    change s*(k:ℝ) ≤ s*(6*(J:ℝ)) at hm
    rw [hsk] at hm
    nlinarith only [hm]
  have hβs : β ≤ 3*s := by
    change (39:ℝ)/(J:ℝ) ≤ 3*s
    apply (div_le_iff₀ hj0).2
    nlinarith only [hsJ]
  exact ⟨hs0,hs1,hsk,hb0,hbJ,hβs,hsJ,by linarith only [hβs,hs1]⟩

private theorem sum_bonus {n : ℕ} (A S : Finset (Fin n)) (β : ℝ) :
    (∑ i ∈ S, if i ∈ A then β else 0) = β*((S ∩ A).card : ℝ) := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- A prefix loses at most the difference between the full scaled bonus and
39; this holds for any subset and thus every permuted prefix. -/
theorem subset_scaled_bonus {n : ℕ} (s β : ℝ) (w : Fin n → ℝ) (A S : Finset (Fin n))
    (hb : β ≤ 3*s) (hβ : β*(A.card:ℝ) = 39) :
    s*(∑ i ∈ S, (w i+if i ∈ A then (3:ℝ) else 0)) ≤
      (∑ i ∈ S, scaledWeight s β w A i) + (3*s*(A.card:ℝ)-39) := by
  have hcard : ((S ∩ A).card : ℝ) ≤ A.card := by exact_mod_cast Finset.card_le_card (Finset.inter_subset_right : S ∩ A ⊆ A)
  have hf := mul_le_mul_of_nonneg_left hcard (sub_nonneg.mpr hb)
  simp only [scaledWeight, Finset.sum_add_distrib, ← Finset.mul_sum, sum_bonus]
  nlinarith only [hf,hβ]

/-- Common lower coordinate, positive mass, and total estimates. -/
theorem scaledWeight_profile {n k : ℕ} (s β F : ℝ) (w : Fin n → ℝ) (A : Finset (Fin n))
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hsk : s*(k:ℝ) = 78) (hb : 0 ≤ β)
    (hβ : β*(A.card:ℝ) = 39) (hlo : ∀ i, -2 ≤ w i)
    (hp : ∑ i,max 0 (w i) ≤ 2*(k:ℝ)) (ht : ∑ i,w i ≤ -(k:ℝ)+F) :
    (∀ i, -2 ≤ scaledWeight s β w A i) ∧
      (∑ i, max 0 (scaledWeight s β w A i)) ≤ 195 ∧
      (∑ i, scaledWeight s β w A i) ≤ -39+s*F := by
  have hb₀ (i : Fin n) : 0 ≤ (if i ∈ A then β else 0) := by
    split
    · exact hb
    · exact le_rfl
  refine ⟨fun i => ?_,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_left (hlo i) hs
    unfold scaledWeight
    linarith only [h,hs1,hb₀ i]
  · have hpiece (i : Fin n) : max 0 (scaledWeight s β w A i) ≤
        s*max 0 (w i)+(if i ∈ A then β else 0) :=
      max_le (add_nonneg (mul_nonneg hs (le_max_left _ _)) (hb₀ i))
        (add_le_add_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hs) _)
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpiece i)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_bonus, Finset.univ_inter, hβ] at h
    have h' := mul_le_mul_of_nonneg_left hp hs
    nlinarith only [h,h',hsk]
  · simp only [scaledWeight, Finset.sum_add_distrib, ← Finset.mul_sum, sum_bonus, Finset.univ_inter, hβ]
    have h := mul_le_mul_of_nonneg_left ht hs
    nlinarith only [h,hsk]

/-- If each batch coordinate has the better cap `g`, the top-subset bound
has two independent slopes: `g+3` and `2` with intercept `13*(g+1)`. -/
theorem scaledWeight_subset_upper {n : ℕ} (s β g : ℝ) (w : Fin n → ℝ) (A S : Finset (Fin n))
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hb : β ≤ 3) (hβ : β*(A.card:ℝ) = 39)
    (hsJ : 13 ≤ s*(A.card:ℝ)) (hg : 0 ≤ g) (hg2 : g ≤ 2)
    (hhi : ∀ i, w i ≤ 2) (hA : ∀ i ∈ A, w i ≤ g) :
    (∑ i ∈ S, scaledWeight s β w A i) ≤ (g+3)*(S.card:ℝ) ∧
    (∑ i ∈ S, scaledWeight s β w A i) ≤ 2*(S.card:ℝ)+13*(g+1) := by
  have hsum : (∑ i ∈ S, scaledWeight s β w A i) ≤
      2*s*(S.card:ℝ) + (β-(2-g)*s)*((S ∩ A).card:ℝ) := by
    have h := Finset.sum_le_sum (s := S) (f := scaledWeight s β w A)
      (g := fun i => 2*s + if i ∈ A then β-(2-g)*s else 0) (fun i _ => by
        by_cases hi : i ∈ A
        · simp only [scaledWeight,if_pos hi]
          have hh := mul_le_mul_of_nonneg_left (hA i hi) hs
          nlinarith only [hh]
        · simp only [scaledWeight,if_neg hi,add_zero]
          rw [mul_comm 2 s]
          exact mul_le_mul_of_nonneg_left (hhi i) hs)
    simpa only [Finset.sum_add_distrib,sum_bonus,Finset.sum_const,nsmul_eq_mul,mul_comm (S.card:ℝ)] using h
  constructor
  · have h := Finset.sum_le_sum (s := S) (f := scaledWeight s β w A)
      (g := fun _ => g+3) (fun i _ => by
        unfold scaledWeight
        by_cases hi : i ∈ A
        · rw [if_pos hi]
          have h := mul_le_mul_of_nonneg_left (hA i hi) hs
          have h' := mul_le_mul_of_nonneg_right hs1 hg
          linarith only [h,h',hb]
        · rw [if_neg hi,add_zero]
          have h := mul_le_mul_of_nonneg_left (hhi i) hs
          linarith only [h,hs1,hg])
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_comm (S.card:ℝ)] using h
  · have hmain := mul_le_mul_of_nonneg_right hs1 (Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card)
    by_cases hb' : 0 ≤ β-(2-g)*s
    · have hcard : ((S ∩ A).card:ℝ) ≤ A.card := by exact_mod_cast Finset.card_le_card (Finset.inter_subset_right : S ∩ A ⊆ A)
      have hbonus := mul_le_mul_of_nonneg_left hcard hb'
      have hcut := mul_le_mul_of_nonneg_left hsJ (sub_nonneg.mpr hg2)
      nlinarith only [hsum,hmain,hbonus,hcut,hβ]
    · have hbonus := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hb')
        (Nat.cast_nonneg (S ∩ A).card : (0:ℝ) ≤ (S ∩ A).card)
      nlinarith only [hsum,hmain,hbonus,hg]

end
end BFAbsolute.Rank78.FixedBatch
