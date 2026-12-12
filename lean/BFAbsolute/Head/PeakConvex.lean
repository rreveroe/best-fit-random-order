import BFAbsolute.Prefix.WithoutReplacement
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Hull

namespace BFAbsolute.Head

open BFAbsolute.Prefix
open scoped BigOperators

/-- The value on any fixed labelled permutation, with the empty prefix included. -/
noncomputable def permPeak {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  peak (wordStep (fun j => x (σ j))) n

private theorem permPeak_mix {n : ℕ} (x y : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    permPeak (a • x + b • y) σ ≤ a * permPeak x σ + b * permPeak y σ := by
  unfold permPeak at *
  apply Finset.sup'_le _ _ _
  intro t ht
  have ht' : t ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
  have h₁ := height_le_peak (wordStep (fun j => x (σ j))) ht'
  have h₂ := height_le_peak (wordStep (fun j => y (σ j))) ht'
  rw [height_wordStep_eq_sum_cast _ ht'] at h₁ h₂ ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)

/-- Average a function of the true maximum of the prefix increments. This
functional includes no BF run or stopping time. -/
noncomputable def peakFunctional {n : ℕ} (φ : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  𝔼 σ : Equiv.Perm (Fin n), φ (permPeak x σ)

/-- The averaged peak functional is symmetric and convex whenever the scalar
postprocessing is nondecreasing and convex. -/
theorem peakFunctional_convex (n : ℕ) {φ : ℝ → ℝ} (hm : Monotone φ)
    (hc : ConvexOn ℝ Set.univ φ) : ConvexOn ℝ Set.univ (@peakFunctional n φ) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  change (𝔼 σ, φ (permPeak (a • x + b • y) σ)) ≤
    a * (𝔼 σ, φ (permPeak x σ)) + b * (𝔼 σ, φ (permPeak y σ))
  rw [Finset.mul_expect, Finset.mul_expect, ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro σ _
  exact (hm (permPeak_mix x y σ ha hb)).trans
    (hc.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)

theorem peakFunctional_permute {n : ℕ} (φ : ℝ → ℝ) (x : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) :
    peakFunctional φ (x ∘ τ) = peakFunctional φ x := by
  unfold peakFunctional
  apply Fintype.expect_equiv (Equiv.mulLeft τ)
  intro σ
  rfl

/-- Orbit-hull comparison for the correct averaged functional; the real
majorization obligation is exactly the convex-hull membership premise. -/
theorem peakFunctional_le_of_orbitHull {n : ℕ} {φ : ℝ → ℝ} (hm : Monotone φ)
    (hc : ConvexOn ℝ Set.univ φ) {x y : Fin n → ℝ}
    (h : x ∈ convexHull ℝ (Set.range fun τ : Equiv.Perm (Fin n) => y ∘ τ)) :
    peakFunctional φ x ≤ peakFunctional φ y := by
  let s := {z ∈ (Set.univ : Set (Fin n → ℝ)) | peakFunctional φ z ≤ peakFunctional φ y}
  have hconv : Convex ℝ s := (peakFunctional_convex n hm hc).convex_le _
  have hin : (Set.range fun τ : Equiv.Perm (Fin n) => y ∘ τ) ⊆ s := by
    rintro z ⟨τ, rfl⟩
    exact ⟨Set.mem_univ _, (peakFunctional_permute φ y τ).le⟩
  exact (convexHull_min hin hconv h).2

end BFAbsolute.Head
