import BFShared.Run
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite affine stability for the distinct-subset-sum perturbation.
No assumptions about an arrival order or a Best Fit trace are needed here. -/

namespace BFAbsolute.DosaSgall

open BFShared
open scoped BigOperators

private theorem affine_pos_near_zero {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ r > 0, ∀ t : ℝ, 0 < t → t < r → 0 < a + t * b := by
  have hden : 0 < |b| + 1 := by positivity
  refine ⟨a / (|b| + 1), div_pos ha hden, fun t ht htr => ?_⟩
  have hbound := (lt_div_iff₀ hden).mp htr
  have hlower := mul_le_mul_of_nonneg_left (neg_abs_le b) ht.le
  linarith [mul_add t |b| 1, mul_neg t |b|]

/-- Finitely many real affine functions keep their strict signs on a common
positive interval. No condition is imposed on the functions vanishing at zero. -/
theorem exists_pos_affine_sign_stability {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    ∃ r > 0, ∀ t : ℝ, 0 < t → t < r → ∀ i,
      (0 < a i → 0 < a i + t * b i) ∧ (a i < 0 → a i + t * b i < 0) := by
  classical
  have hs (s : Finset ι) : ∃ r > 0, ∀ t : ℝ, 0 < t → t < r → ∀ i ∈ s,
      (0 < a i → 0 < a i + t * b i) ∧ (a i < 0 → a i + t * b i < 0) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨r, hr, H⟩ := ih
      have hlocal : ∃ q > 0, ∀ t : ℝ, 0 < t → t < q →
          (0 < a i → 0 < a i + t * b i) ∧ (a i < 0 → a i + t * b i < 0) := by
        rcases lt_trichotomy (a i) 0 with hn | he | hp
        · obtain ⟨q, hq, h⟩ := affine_pos_near_zero (neg_pos.mpr hn) (-b i)
          refine ⟨q, hq, fun t ht htq => ⟨fun hp => (hn.not_gt hp).elim, fun _ => ?_⟩⟩
          simpa only [mul_neg, ← neg_add_rev, add_comm, neg_pos] using h t ht htq
        · exact ⟨1, zero_lt_one, by simp [he]⟩
        · obtain ⟨q, hq, h⟩ := affine_pos_near_zero hp (b i)
          exact ⟨q, hq, fun t ht htq => ⟨fun _ => h t ht htq, fun hn => (hp.not_gt hn).elim⟩⟩
      obtain ⟨q, hq, h⟩ := hlocal
      refine ⟨min r q, lt_min hr hq, fun t ht htmin j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact h t ht (htmin.trans_le (min_le_right _ _))
      · exact H t ht (htmin.trans_le (min_le_left _ _)) j hj
  obtain ⟨r, hr, h⟩ := hs Finset.univ
  exact ⟨r, hr, fun t ht htr i => h t ht htr i (Finset.mem_univ _)⟩

/-- One plus the sum of all nonnegative offsets (defined in the rationals). -/
def perturbAffineC {α : Type*} [Fintype α] (d : α → ℚ) : ℚ := 1 + ∑ a, d a

/-- The perturbed size, parameterized by a real step for the stability argument. -/
noncomputable def perturbAffineSize (I : Instance) (d : Label I → ℚ) (ε : ℝ)
    (a : Label I) : ℝ := (1 - (perturbAffineC d : ℝ) * ε) * I.size a + ε * (d a : ℝ)

/-- Exact expansion of each subset sum. -/
theorem sum_perturbAffineSize (I : Instance) (d : Label I → ℚ) (ε : ℝ)
    (S : Finset (Label I)) :
    (∑ a ∈ S, perturbAffineSize I d ε a) =
      (1 - (perturbAffineC d : ℝ) * ε) * (∑ a ∈ S, I.size a) +
        ε * (∑ a ∈ S, (d a : ℝ)) := by
  simp only [perturbAffineSize, Finset.sum_add_distrib, Finset.mul_sum]

/-- At an old tie the first term vanishes, leaving precisely the offset difference. -/
theorem sum_perturbAffineSize_sub (I : Instance) (d : Label I → ℚ) (ε : ℝ)
    (S T : Finset (Label I)) :
    (∑ a ∈ T, perturbAffineSize I d ε a) - (∑ a ∈ S, perturbAffineSize I d ε a) =
      (1 - (perturbAffineC d : ℝ) * ε) * ((∑ a ∈ T, I.size a) - (∑ a ∈ S, I.size a)) +
        ε * ((∑ a ∈ T, (d a : ℝ)) - (∑ a ∈ S, (d a : ℝ))) := by
  rw [sum_perturbAffineSize, sum_perturbAffineSize]
  ring

/-- Exact slack expansion: at an exact fit, only the strictly positive margin
from the offsets and the contraction remains. -/
theorem one_sub_sum_perturbAffineSize (I : Instance) (d : Label I → ℚ) (ε : ℝ)
    (S : Finset (Label I)) :
    1 - (∑ a ∈ S, perturbAffineSize I d ε a) =
      (1 - (perturbAffineC d : ℝ) * ε) * (1 - (∑ a ∈ S, I.size a)) +
        ε * ((perturbAffineC d : ℝ) - (∑ a ∈ S, (d a : ℝ))) := by
  rw [sum_perturbAffineSize]
  ring

/-- Inequalities guaranteed by a small affine perturbation; every old feasible
subset becomes strictly feasible, including old exact fits. -/
structure PerturbAffinePreserves (I : Instance) (d : Label I → ℚ) (ε : ℝ) : Prop where
  scale_pos : 0 < 1 - (perturbAffineC d : ℝ) * ε
  size_pos : ∀ a, 0 < perturbAffineSize I d ε a
  size_le_one : ∀ a, perturbAffineSize I d ε a ≤ 1
  strict : ∀ S T : Finset (Label I), (∑ a ∈ S, I.size a) < (∑ a ∈ T, I.size a) →
    (∑ a ∈ S, perturbAffineSize I d ε a) < (∑ a ∈ T, perturbAffineSize I d ε a)
  refused : ∀ S : Finset (Label I), 1 < (∑ a ∈ S, I.size a) →
    1 < (∑ a ∈ S, perturbAffineSize I d ε a)
  feasible : ∀ S : Finset (Label I), (∑ a ∈ S, I.size a) ≤ 1 →
    (∑ a ∈ S, perturbAffineSize I d ε a) < 1

theorem PerturbAffinePreserves.fit_iff {I : Instance} {d : Label I → ℚ} {ε : ℝ}
    (h : PerturbAffinePreserves I d ε) (S : Finset (Label I)) :
    (∑ a ∈ S, perturbAffineSize I d ε a) ≤ 1 ↔ (∑ a ∈ S, I.size a) ≤ 1 := by
  exact ⟨fun hs => le_of_not_gt (fun hn => (h.refused S hn).not_ge hs),
    fun hs => (h.feasible S hs).le⟩

/-- One real radius works simultaneously for the contraction, all old strict
subset comparisons and the capacity tests of all subsets. -/
theorem exists_pos_perturbAffine_radius (I : Instance) (d : Label I → ℚ)
    (hd : ∀ a, 0 ≤ d a) :
    ∃ r > 0, ∀ ε : ℝ, 0 < ε → ε < r → PerturbAffinePreserves I d ε := by
  classical
  let C : ℝ := perturbAffineC d
  let L (S : Finset (Label I)) : ℝ := ∑ a ∈ S, I.size a
  let D (S : Finset (Label I)) : ℝ := ∑ a ∈ S, (d a : ℝ)
  have hd' (a : Label I) : 0 ≤ (d a : ℝ) := by exact_mod_cast hd a
  have hC : C = 1 + D Finset.univ := by simp [C, perturbAffineC, D, Rat.cast_sum]
  have hmargin (S : Finset (Label I)) : 0 < C - D S := by
    have hle : D S ≤ D Finset.univ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun a _ _ => hd' a)
    linarith
  have hCpos : 0 < C := by simpa [D] using hmargin ∅
  let intercept : (Finset (Label I) × Finset (Label I)) ⊕ Finset (Label I) → ℝ
    | .inl (S, T) => L T - L S
    | .inr S => L S - 1
  let slope : (Finset (Label I) × Finset (Label I)) ⊕ Finset (Label I) → ℝ
    | .inl (S, T) => D T - D S - C * (L T - L S)
    | .inr S => D S - C * L S
  obtain ⟨r, hr, h⟩ := exists_pos_affine_sign_stability intercept slope
  refine ⟨min r (1 / C), lt_min hr (div_pos zero_lt_one hCpos), fun ε hε hεr => ?_⟩
  have hscale : 0 < 1 - C * ε := by
    have hb := (lt_div_iff₀ hCpos).mp (hεr.trans_le (min_le_right _ _))
    simpa [mul_comm ε C] using sub_pos.mpr hb
  have hs := h ε hε (hεr.trans_le (min_le_left _ _))
  have hfit (S : Finset (Label I)) (hS : L S ≤ 1) :
      (∑ a ∈ S, perturbAffineSize I d ε a) < 1 := by
    apply sub_pos.mp
    rw [one_sub_sum_perturbAffineSize]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hscale.le (sub_nonneg.mpr hS))
      (mul_pos hε (hmargin S))
  refine ⟨hscale, fun a => ?_, fun a => ?_, fun S T hST => ?_, fun S hS => ?_, hfit⟩
  · exact add_pos_of_pos_of_nonneg (mul_pos hscale (I.size_pos a)) (mul_nonneg hε.le (hd' a))
  · have ha : L {a} ≤ 1 := by simpa [L] using I.size_le_one a
    simpa using (hfit {a} ha).le
  · apply sub_pos.mp
    rw [sum_perturbAffineSize_sub]
    have hp : 0 < L T - L S + ε * (D T - D S - C * (L T - L S)) :=
      (hs (.inl (S, T))).1 (sub_pos.mpr hST)
    change 0 < (1 - C * ε) * (L T - L S) + ε * (D T - D S)
    convert hp using 1
    ring
  · apply sub_pos.mp
    rw [sum_perturbAffineSize]
    have hp : 0 < L S - 1 + ε * (D S - C * L S) :=
      (hs (.inr S)).1 (sub_pos.mpr hS)
    change 0 < (1 - C * ε) * L S + ε * D S - 1
    convert hp using 1
    ring

/-- There is a positive rational step below any prescribed positive real bound.
For rational original sizes and offsets, each resulting size is rational. -/
theorem exists_rat_perturbAffine (I : Instance) (d : Label I → ℚ) (hd : ∀ a, 0 ≤ d a)
    (hI : ∀ a, ∃ q : ℚ, I.size a = (q : ℝ)) (bound : ℝ) (hbound : 0 < bound) :
    ∃ ε : ℚ, 0 < ε ∧ (ε : ℝ) < bound ∧ PerturbAffinePreserves I d (ε : ℝ) ∧
      ∀ a, ∃ q : ℚ, perturbAffineSize I d (ε : ℝ) a = (q : ℝ) := by
  obtain ⟨r, hr, h⟩ := exists_pos_perturbAffine_radius I d hd
  obtain ⟨ε, hε, hεr⟩ := exists_rat_btwn (lt_min hr hbound)
  refine ⟨ε, by exact_mod_cast hε, hεr.trans_le (min_le_right _ _),
    h ε hε (hεr.trans_le (min_le_left _ _)), fun a => ?_⟩
  obtain ⟨q, hq⟩ := hI a
  refine ⟨(1 - perturbAffineC d * ε) * q + ε * d a, ?_⟩
  simp [perturbAffineSize, hq]

end BFAbsolute.DosaSgall
