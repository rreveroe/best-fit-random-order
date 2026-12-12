import BFAbsolute.Rank78.WeakMajor
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Ring.RingNF

namespace BFAbsolute.Rank78

open Finset
open scoped BigOperators

noncomputable section

private def rank78Extend {n : ℕ} (x : Fin n → ℝ) (i : ℕ) : ℝ :=
  if hi : i < n then x ⟨i, hi⟩ else 0

private theorem rank78Extend_nonneg {n : ℕ} {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (j : ℕ) : 0 ≤ rank78Extend w j := by
  by_cases hj : j < n
  · exact (show 0 ≤ rank78Extend w j by simpa [rank78Extend, hj] using hw ⟨j, hj⟩)
  · simp [rank78Extend, hj]

private theorem sum_rank78Prefix_range {n r : ℕ} (hr : r ≤ n) (v : ℕ → ℝ) :
    (∑ i ∈ rank78Prefix hr, v i) = ∑ j ∈ range r, v j := by
  rw [rank78Prefix, sum_map]
  change (∑ i : Fin r, v i) = ∑ j ∈ range r, v j
  clear hr
  induction r with
  | zero => simp
  | succ r ih =>
      rw [Fin.sum_univ_castSucc, sum_range_succ]
      simp only [Fin.coe_castSucc, Fin.val_last, ih]

/-- Abel summation: nonnegative decreasing coefficients test initial sums. -/
private theorem rank78_ordered_weight_le {n : ℕ} {x y w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw' : Antitone w)
    (hp : ∀ r (hr : r ≤ n), (∑ i ∈ rank78Prefix hr, x i) ≤ ∑ i ∈ rank78Prefix hr, y i) :
    (∑ i, w i * x i) ≤ ∑ i, w i * y i := by
  let v := rank78Extend w
  let d := rank78Extend (fun i => x i - y i)
  have hpre (r : ℕ) (hr : r ≤ n) : (∑ j ∈ range r, d j) ≤ 0 := by
    rw [← sum_rank78Prefix_range hr d]
    have heq : (∑ i ∈ rank78Prefix hr, d i) = ∑ i ∈ rank78Prefix hr, (x i - y i) := by
      exact sum_congr rfl fun i _ => by simp [d, rank78Extend, i.isLt]
    rw [heq, sum_sub_distrib]
    exact sub_nonpos.mpr (hp r hr)
  have h := Finset.sum_range_by_parts v d n
  simp only [smul_eq_mul] at h
  have ht : v (n - 1) * (∑ i ∈ range n, d i) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (rank78Extend_nonneg hw _) (hpre n le_rfl)
  have hs : 0 ≤ ∑ i ∈ range (n - 1), (v (i + 1) - v i) * (∑ j ∈ range (i + 1), d j) := by
    apply sum_nonneg
    intro i hi
    have hi' := mem_range.mp hi
    have h₁ : i < n := by omega
    have h₂ : i + 1 < n := by omega
    have h₃ : v (i + 1) ≤ v i := by
      simpa [v, rank78Extend, h₁, h₂] using
        (hw' (show (⟨i, h₁⟩ : Fin n) ≤ ⟨i + 1, h₂⟩ from Nat.le_succ i))
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h₃) (hpre (i + 1) h₂.le)
  have hz : (∑ j ∈ range n, v j * d j) ≤ 0 := by
    rw [h]
    exact sub_nonpos.mpr (ht.trans hs)
  rw [← sum_rank78Prefix_range (le_refl n) (fun j => v j * d j), rank78Prefix, sum_map] at hz
  have hz' : (∑ i, w i * (x i - y i)) ≤ 0 := by
    simpa [v, d, rank78Extend, Fin.coe_castLEEmb, Fin.coe_castLE] using hz
  simp only [mul_sub, sum_sub_distrib, sub_nonpos] at hz'
  exact hz'

private theorem rank78_weight_le_perm {n : ℕ} {x y w : Fin n → ℝ}
    (hxy : rank78WeakMajorized x y) (hw : ∀ i, 0 ≤ w i) :
    ∃ τ : Equiv.Perm (Fin n), (∑ i, w i * x i) ≤ ∑ i, w i * y (τ i) := by
  let σ := Tuple.sort (fun i => OrderDual.toDual (w i))
  have hσ : Antitone (w ∘ σ) := Tuple.monotone_sort (fun i => OrderDual.toDual (w i))
  have hp (r : ℕ) (hr : r ≤ n) :
      (∑ i ∈ rank78Prefix hr, (x ∘ σ) i) ≤ ∑ i ∈ rank78Prefix hr, y i := by
    let s := (rank78Prefix hr).map σ.toEmbedding
    have hsr : s.card = r := by simp [s]
    have hh := hxy s (by simpa [hsr] using hr)
    simpa [s, sum_map, Function.comp_def] using hh
  refine ⟨σ.symm, ?_⟩
  calc
    (∑ i, w i * x i) = ∑ i, w (σ i) * x (σ i) := (Equiv.sum_comp σ (fun i => w i * x i)).symm
    _ ≤ ∑ i, w (σ i) * y i := rank78_ordered_weight_le (fun i => hw (σ i)) hσ hp
    _ = ∑ i, w i * y (σ.symm i) := Fintype.sum_equiv σ _ _ (by simp)

private theorem rank78_pos_sq_step (r u : ℝ) :
    (max 0 (r + u)) ^ 2 ≤ (max 0 r) ^ 2 + 2 * max 0 r * u + u ^ 2 := by
  by_cases hr : 0 ≤ r
  · rw [max_eq_right hr, ← show (r + u) ^ 2 = r ^ 2 + 2 * r * u + u ^ 2 by ring]
    by_cases hs : 0 ≤ r + u
    · rw [max_eq_right hs]
    · rw [max_eq_left (le_of_not_ge hs), zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact sq_nonneg _
  · have hr' : r ≤ 0 := le_of_not_ge hr
    have hzero : (max 0 r) = 0 := max_eq_left hr'
    simp only [hzero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul, zero_add]
    by_cases hs : 0 ≤ r + u
    · have hu : r + u ≤ u := by linarith only [hr']
      rw [max_eq_right hs]
      simpa only [pow_two] using mul_le_mul hu hu hs (hs.trans hu)
    · rw [max_eq_left (le_of_not_ge hs), zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact sq_nonneg _

/-- Weak majorization is realized by a dominating point in the convex hull
of the finitely many permutations. Squared positive deficits at a minimizer
supply nonnegative support coefficients, without an abstract separation theorem. -/
theorem exists_ge_mem_perm_convexHull_of_rank78WeakMajorized {n : ℕ} {x y : Fin n → ℝ}
    (hxy : rank78WeakMajorized x y) :
    ∃ z ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) => y ∘ σ), x ≤ z := by
  classical
  let S : Set (Fin n → ℝ) := Set.range fun σ : Equiv.Perm (Fin n) => y ∘ σ
  let K := convexHull ℝ S
  change ∃ z ∈ K, x ≤ z
  have hc : IsCompact K := (Set.finite_range _).isCompact_convexHull
  have hne : K.Nonempty := (Set.range_nonempty _).mono (subset_convexHull ℝ S)
  let F (z : Fin n → ℝ) : ℝ := ∑ i, (max 0 (x i - z i)) ^ 2
  have hF : Continuous F := by
    unfold F
    exact continuous_finset_sum _ fun i _ =>
      (continuous_const.max (continuous_const.sub (continuous_apply i))).pow 2
  obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn hne hF.continuousOn
  let c (i : Fin n) : ℝ := max 0 (x i - p i)
  have hnon (i : Fin n) : 0 ≤ c i := le_max_left _ _
  have hsupport (z : Fin n → ℝ) (hz : z ∈ K) :
      (∑ i, c i * z i) ≤ ∑ i, c i * p i := by
    by_contra! hgt
    let D : ℝ := ∑ i, c i * (z i - p i)
    let Q : ℝ := ∑ i, (z i - p i) ^ 2
    have hD : 0 < D := by
      unfold D
      simp only [mul_sub, sum_sub_distrib]
      exact sub_pos.mpr hgt
    have hQ : 0 ≤ Q := sum_nonneg fun i _ => sq_nonneg (z i - p i)
    let t := D / (D + Q + 1)
    have hden : 0 < D + Q + 1 := by linarith only [hD, hQ]
    have ht : 0 < t := div_pos hD hden
    have ht1 : t ≤ 1 := (div_le_iff₀ hden).mpr (by linarith only [hQ])
    have htQ : t * Q ≤ D := by
      dsimp only [t]
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      exact mul_le_mul_of_nonneg_left (by linarith only [hD]) hD.le
    let q : Fin n → ℝ := (1 - t) • p + t • z
    have hq : q ∈ K := (convex_convexHull ℝ S) hp hz
      (sub_nonneg.mpr ht1) ht.le (sub_add_cancel 1 t)
    have hFb : F q ≤ F p - 2 * t * D + t ^ 2 * Q := by
      unfold F D Q
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have he : x i - q i = x i - p i + t * (p i - z i) := by
        simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [he]
      calc
        _ ≤ c i ^ 2 + 2 * c i * (t * (p i - z i)) + (t * (p i - z i)) ^ 2 :=
          rank78_pos_sq_step _ _
        _ = _ := by dsimp only [c]; ring
    have hbetter : F q < F p := by
      have hprod := mul_le_mul_of_nonneg_left htQ ht.le
      have hpos := mul_pos ht hD
      nlinarith only [hFb, hprod, hpos]
    exact (not_lt_of_ge (hmin hq)) hbetter
  obtain ⟨σ, hσ⟩ := rank78_weight_le_perm hxy hnon
  have hdot : (∑ i, c i * (x i - p i)) ≤ 0 := by
    simp only [mul_sub, sum_sub_distrib, sub_nonpos]
    exact hσ.trans (hsupport (y ∘ σ) (subset_convexHull ℝ S ⟨σ, rfl⟩))
  have hsquare (i : Fin n) : c i * (x i - p i) = c i ^ 2 := by
    dsimp only [c]
    by_cases hi : 0 ≤ x i - p i
    · simp only [max_eq_right hi, pow_two]
    · simp [max_eq_left (le_of_not_ge hi)]
  simp_rw [hsquare] at hdot
  refine ⟨p, hp, fun i => ?_⟩
  by_contra! hi
  have hci : 0 < c i := (sub_pos.mpr hi).trans_le (le_max_right _ _)
  have hle : c i ^ 2 ≤ ∑ j, c j ^ 2 :=
    single_le_sum (fun j _ => sq_nonneg (c j)) (mem_univ i)
  exact (not_lt_of_ge (hle.trans hdot)) (sq_pos_of_ne_zero hci.ne')

/-- The generic monotone symmetric convex comparison used for the finite
Bernoulli expectation. No continuity of the function is needed. -/
theorem monotone_symmetric_convex_le_of_rank78WeakMajorized {n : ℕ}
    {x y : Fin n → ℝ} {f : (Fin n → ℝ) → ℝ}
    (hxy : rank78WeakMajorized x y) (hf : ConvexOn ℝ Set.univ f) (hm : Monotone f)
    (hs : ∀ (z : Fin n → ℝ) (σ : Equiv.Perm (Fin n)), f (z ∘ σ) = f z) : f x ≤ f y := by
  obtain ⟨z, hz, hxz⟩ := exists_ge_mem_perm_convexHull_of_rank78WeakMajorized hxy
  have hsub : Set.range (fun σ : Equiv.Perm (Fin n) => y ∘ σ) ⊆ { z ∈ Set.univ | f z ≤ f y } := by
    rintro _ ⟨σ, rfl⟩
    simp [hs]
  exact (hm hxz).trans ((convexHull_min hsub (hf.convex_le (f y)) hz).2)

/-- Apply the generic convex comparison directly to the padded comparator. -/
theorem monotone_symmetric_convex_le_rank78Comparator {n h : ℕ} {T : ℝ}
    {x : Fin n → ℝ} {f : (Fin n → ℝ) → ℝ}
    (hlo : ∀ i, -2 ≤ x i) (hhi : ∀ i, x i ≤ 2)
    (hpos : (∑ i, max 0 (x i)) ≤ 2 * (h : ℝ)) (htotal : (∑ i, x i) ≤ T)
    (hfit : 2 * (h : ℝ) - T ≤ 2 * ((n : ℝ) - h))
    (hf : ConvexOn ℝ Set.univ f) (hm : Monotone f)
    (hs : ∀ (z : Fin n → ℝ) (σ : Equiv.Perm (Fin n)), f (z ∘ σ) = f z) :
    f x ≤ f (rank78Comparator n h T) :=
  monotone_symmetric_convex_le_of_rank78WeakMajorized
    (rank78WeakMajorized_comparator hlo hhi hpos htotal hfit) hf hm hs

end

end BFAbsolute.Rank78
