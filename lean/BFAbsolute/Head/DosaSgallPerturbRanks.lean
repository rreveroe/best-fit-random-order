import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.SDiff

namespace BFAbsolute.DosaSgall

open scoped BigOperators

/-- Finite positive rank weights, with each entry strictly exceeding the sum
of all later entries. Thus the first difference of two finite subsets decides
which has the larger perturbation sum. -/
def rankWeights : (n : ℕ) → Fin n → ℕ
  | 0, j => j.elim0
  | n + 1, j => Fin.cases ((∑ i : Fin n, rankWeights n i) + 1) (rankWeights n) j

theorem rankWeights_dominates {n : ℕ} (i : Fin n) :
    (∑ j : Fin n, if i < j then rankWeights n j else 0) < rankWeights n i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · have hz (j : Fin n) : (0 : Fin (n + 1)) < j.succ := Nat.zero_lt_succ _
      rw [Fin.sum_univ_succ]
      simp only [Fin.lt_irrefl, if_false, zero_add, hz, if_true, rankWeights, Fin.cases_zero, Fin.cases_succ]
      exact Nat.lt_succ_self _
    · rw [Fin.sum_univ_succ]
      simp only [not_lt_of_ge (Fin.zero_le _), if_false, zero_add, Fin.succ_lt_succ_iff, rankWeights, Fin.cases_succ]
      exact ih k

theorem rankWeights_pos {n : ℕ} (i : Fin n) : 0 < rankWeights n i :=
  (Nat.zero_le _).trans_lt (rankWeights_dominates i)

/-- The leading difference determines the strict comparison, even if the
subsets have an overlapping part of arbitrary weight. -/
theorem rankWeights_sum_lt_of_leading {n : ℕ} (S T : Finset (Fin n)) (i : Fin n)
    (hi : i ∈ S) (hi' : i ∉ T) (hfirst : ∀ j ∈ T \ S, i < j) :
    (∑ j ∈ T, rankWeights n j) < ∑ j ∈ S, rankWeights n j := by
  classical
  let w := rankWeights n
  have hother : (∑ j ∈ T \ S, w j) < w i := by
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := w)
      (show T \ S ⊆ Finset.univ.filter (fun j => i < j) from
        fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfirst j hj⟩)
      (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_filter] at hs
    exact hs.trans_lt (rankWeights_dominates i)
  have hS : w i ≤ ∑ j ∈ S \ T, w j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_sdiff.mpr ⟨hi, hi'⟩)
  have heS : (∑ j ∈ S \ T, w j) + (∑ j ∈ S ∩ T, w j) = ∑ j ∈ S, w j := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr (fun j hj hj' =>
      (Finset.mem_sdiff.mp hj).2 (Finset.mem_inter.mp hj').2)), Finset.sdiff_union_inter]
  have heT : (∑ j ∈ T \ S, w j) + (∑ j ∈ S ∩ T, w j) = ∑ j ∈ T, w j := by
    rw [Finset.inter_comm S T, ← Finset.sum_union (Finset.disjoint_left.mpr (fun j hj hj' =>
      (Finset.mem_sdiff.mp hj).2 (Finset.mem_inter.mp hj').2)), Finset.sdiff_union_inter]
  change (∑ j ∈ T, w j) < ∑ j ∈ S, w j
  omega

/-- No distinct subsets have equal rank weight. -/
theorem rankWeights_sum_injective (n : ℕ) : Function.Injective (fun S : Finset (Fin n) => ∑ i ∈ S, rankWeights n i) := by
  classical
  intro S T he
  by_contra hne
  let U := (S \ T) ∪ (T \ S)
  have hU : U.Nonempty := by
    by_contra hn
    have heU := Finset.not_nonempty_iff_eq_empty.mp hn
    apply hne
    ext j
    constructor
    · intro hS
      by_contra hT
      have hm : j ∈ U := Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hS, hT⟩))
      rw [heU] at hm
      exact Finset.notMem_empty _ hm
    · intro hT
      by_contra hS
      have hm : j ∈ U := Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hT, hS⟩))
      rw [heU] at hm
      exact Finset.notMem_empty _ hm
  let i := U.min' hU
  have hi := Finset.min'_mem U hU
  rcases Finset.mem_union.mp hi with h | h
  · obtain ⟨hiS, hiT⟩ := Finset.mem_sdiff.mp h
    have hf (j : Fin n) (hj : j ∈ T \ S) : i < j :=
      lt_of_le_of_ne (Finset.min'_le U _ (Finset.mem_union.mpr (Or.inr hj)))
        (fun heq => by have hh := (Finset.mem_sdiff.mp hj).1; rw [← heq] at hh; exact hiT hh)
    exact (ne_of_lt (rankWeights_sum_lt_of_leading S T i hiS hiT hf)) he.symm
  · obtain ⟨hiT, hiS⟩ := Finset.mem_sdiff.mp h
    have hf (j : Fin n) (hj : j ∈ S \ T) : i < j :=
      lt_of_le_of_ne (Finset.min'_le U _ (Finset.mem_union.mpr (Or.inl hj)))
        (fun heq => by have hh := (Finset.mem_sdiff.mp hj).1; rw [← heq] at hh; exact hiS hh)
    exact (ne_of_lt (rankWeights_sum_lt_of_leading T S i hiT hiS hf)) he

end BFAbsolute.DosaSgall
