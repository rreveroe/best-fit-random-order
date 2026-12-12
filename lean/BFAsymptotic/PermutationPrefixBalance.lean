import BFAsymptotic.TemplateDemandVariance
import BFAsymptotic.FiniteMartingaleMax

namespace BFAsymptotic
open WarmSampling
open scoped Classical

noncomputable section

/-- Predictability on the first j revealed labels; the value is allowed to
read their order. This does not impose independence of future letters. -/
def PrefixMeasurable {N : ℕ} (j : ℕ) (f : Equiv.Perm (Fin N) → ℝ) : Prop :=
  ∀ π σ, (∀ i : Fin N, i.val < j → π i = σ i) → f π = f σ

def permPrefix {N : ℕ} (a : Fin N → ℝ) (j : ℕ) (π : Equiv.Perm (Fin N)) : ℝ :=
  ∑ i : Fin N, if i.val < j then a (π i) else 0

theorem permPrefix_measurable {N : ℕ} (a : Fin N → ℝ) (j : ℕ) : PrefixMeasurable j (permPrefix a j) := by
  intro π σ h
  unfold permPrefix
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < j
  · simp only [if_pos hi,h i hi]
  · simp only [if_neg hi]

private theorem prefix_comp_swap {N : ℕ} {j : ℕ} (F : Equiv.Perm (Fin N) → ℝ)
    (hF : PrefixMeasurable j F) (a b : Fin N) (ha : j ≤ a.val) (hb : j ≤ b.val) (π : Equiv.Perm (Fin N)) :
    F ((Equiv.swap a b).trans π) = F π := by
  apply hF
  intro i hi
  have h₁ : i ≠ a := fun h => (not_lt_of_ge ha) (h ▸ hi)
  have h₂ : i ≠ b := fun h => (not_lt_of_ge hb) (h ▸ hi)
  simp only [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne h₁ h₂]

theorem average_swap_positions {N : ℕ} (F : Equiv.Perm (Fin N) → ℝ) (a b : Fin N) :
    (permLaw N).average (fun π => F ((Equiv.swap a b).trans π)) = (permLaw N).average F := by
  simp only [permLaw,uniform_average_mean]
  exact mean_comp ⟨fun π => (Equiv.swap a b).trans π,fun π => (Equiv.swap a b).symm.trans π,
    fun π => Equiv.ext (fun i => by simp),fun π => Equiv.ext (fun i => by simp)⟩ F

set_option maxHeartbeats 900000 in
/-- A predictable multiplier sees the unrevealed letters through their
residual mean. This is a finite permutation identity proved by swapping
any two positions after the deterministic prefix. -/
theorem perm_predictable_next {N j : ℕ} (hj : j < N) (a : Fin N → ℝ)
    (F : Equiv.Perm (Fin N) → ℝ) (hF : PrefixMeasurable j F) :
    (permLaw N).average (fun π => F π*a (π ⟨j,hj⟩)) =
      (permLaw N).average (fun π => F π*((∑ i : Fin N, a i)-permPrefix a j π)/((N:ℝ)-j)) := by
  let p := permLaw N
  let i : Fin N := ⟨j,hj⟩
  let R := (Finset.univ : Finset (Fin N)).filter (fun r => j ≤ r.val)
  let U := p.average (fun π => F π*a (π i))
  have hu (r : Fin N) (hr : r ∈ R) : p.average (fun π => F π*a (π r)) = U := by
    have h := average_swap_positions (fun π => F π*a (π i)) i r
    simp only [Equiv.trans_apply,Equiv.swap_apply_left,prefix_comp_swap F hF i r (show j ≤ i.val from le_rfl) (Finset.mem_filter.mp hr).2] at h
    exact h
  have hR : R.card = N-j := by
    let S := (Finset.univ : Finset (Fin N)).filter (fun i => i.val < j)
    have hs : S.card = j := prefix_indices_card N j hj.le
    have ht := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset (Fin N))) (fun i => i.val < j)
    rw [Finset.card_univ,Fintype.card_fin] at ht
    simp only [not_lt] at ht
    change S.card+R.card=N at ht
    omega
  have hsum (π : Equiv.Perm (Fin N)) : (∑ r ∈ R, a (π r)) = (∑ i : Fin N, a i)-permPrefix a j π := by
    have he := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin N)))
      (p := fun i => i.val < j) (f := fun i => a (π i))
    rw [Equiv.sum_comp] at he
    simp only [not_lt] at he
    have hpre : permPrefix a j π = ∑ i : Fin N with i.val < j, a (π i) := by
      rw [permPrefix,Finset.sum_filter]
    rw [hpre]
    linarith only [he]
  have he : ((N:ℝ)-j)*U = p.average (fun π => F π*((∑ i : Fin N, a i)-permPrefix a j π)) := by
    calc
      _ = ∑ r ∈ R, p.average (fun π => F π*a (π r)) := by
        rw [Finset.sum_congr rfl hu,Finset.sum_const,nsmul_eq_mul,hR,Nat.cast_sub hj.le]
      _ = _ := by rw [← finite_avg_sum]; simp only [← Finset.mul_sum,hsum]
  have hden : 0 < (N:ℝ)-j := sub_pos.mpr (by exact_mod_cast hj)
  have he' : p.average (fun π => F π*((∑ i : Fin N, a i)-permPrefix a j π)/((N:ℝ)-j)) =
      (((N:ℝ)-j)⁻¹)*p.average (fun π => F π*((∑ i : Fin N, a i)-permPrefix a j π)) := by
    simp only [div_eq_mul_inv,mul_comm (a := _ ) (b := ((N:ℝ)-j)⁻¹),finite_avg_scale]
  change U = _
  rw [he',← he,← mul_assoc,inv_mul_cancel₀ hden.ne',one_mul]

end
end BFAsymptotic
