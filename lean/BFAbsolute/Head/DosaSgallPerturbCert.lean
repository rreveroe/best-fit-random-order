import BFAbsolute.Head.DosaSgallPerturbRanks
import BFAbsolute.Head.DosaSgallPerturbReplay
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace BFAbsolute.DosaSgall

open BFShared BFAbsolute.Cut
open scoped BigOperators

private theorem destAt_le_length (I : Instance) (π : Order I) (j : Fin I.n) :
    destAt I π j ≤ (stateAfter I π j.val).length := by
  cases ht : target (stateAfter I π j.val) (I.size (π j)) with
  | none => simp [destAt, ht]
  | some b => simp [destAt, ht, b.isLt.le]

/-- In any prefix containing two bins, the earlier-numbered bin has a
receipt strictly before the first receipt of the later-numbered bin. -/
theorem earlier_bin_has_earlier_receipt (I : Instance) (π : Order I) (t : ℕ) (ht : t ≤ I.n)
    (b c : Fin (stateAfter I π t).length) (hbc : b.val < c.val) :
    ∃ i ∈ receipts I π b.val t, ∀ j ∈ receipts I π c.val t, i < j := by
  classical
  let S := receipts I π c.val t
  have hp := load_pos_of_lt I π t c.val c.isLt
  rw [load_eq_sum_receipts I π c.val t ht] at hp
  change (0 : ℝ) < ∑ i ∈ S, I.size (π i) at hp
  have hS : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hp
    exact (lt_irrefl _) hp
  let j := S.min' hS
  have hj := Finset.min'_mem S hS
  have hdest : c.val = destAt I π j := (mem_receipts.mp hj).2
  have hcl : c.val ≤ (stateAfter I π j.val).length := by rw [hdest]; exact destAt_le_length I π j
  have hl : b.val < (stateAfter I π j.val).length := hbc.trans_le hcl
  have hf := load_pos_of_lt I π j.val b.val hl
  rw [load_eq_sum_receipts I π b.val j.val j.isLt.le] at hf
  have hN : (receipts I π b.val j.val).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hf
    exact (lt_irrefl _) hf
  obtain ⟨i, hi⟩ := hN
  obtain ⟨hij, hid⟩ := mem_receipts.mp hi
  exact ⟨i, mem_receipts.mpr ⟨hij.trans (mem_receipts.mp hj).1, hid⟩,
    fun k hk => hij.trans_le (Finset.min'_le S _ hk)⟩

private theorem sum_size_image (I : Instance) (π : Order I) (x : Label I → ℝ) (S : Finset (Fin I.n)) :
    (∑ i ∈ S.image π, x i) = ∑ i ∈ S, x (π i) :=
  Finset.sum_image (fun _ _ _ _ he => π.injective he)

/-- A checked certificate for the dyadic refinement: all strictly ordered
subset sums and capacity comparisons are supplied by separate finite tests,
and the rank weights automatically settle every old load tie in favor of
its actual earliest-opened bin. -/
theorem traceRefinement_of_rank_weights (I : Instance) (π : Order I) (x : Label I → ℝ) (α β : ℝ)
    (hβ : 0 < β)
    (hForm : ∀ a : Label I, x a = α * I.size a + β * (rankWeights I.n (π.symm a) : ℝ))
    (hstrict : ∀ S T : Finset (Label I), (∑ a ∈ S, I.size a) < (∑ a ∈ T, I.size a) →
      (∑ a ∈ S, x a) < ∑ a ∈ T, x a)
    (hfit : ∀ S : Finset (Label I), (∑ a ∈ S, x a) ≤ 1 ↔ (∑ a ∈ S, I.size a) ≤ 1) :
    TraceRefinement I π x := by
  classical
  have hload (j : Fin I.n) (b : Fin (stateAfter I π j.val).length) :
      (stateAfter I π j.val).get b = ∑ i ∈ receipts I π b.val j.val, I.size (π i) := by
    rw [← load_eq_get _ b, load_eq_sum_receipts I π b.val j.val j.isLt.le]
  have hsum (S : Finset (Fin I.n)) : (∑ i ∈ S, x (π i)) =
      α * (∑ i ∈ S, I.size (π i)) + β * ↑(∑ i ∈ S, rankWeights I.n i) := by
    simp_rw [hForm, π.symm_apply_apply]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Nat.cast_sum]
  constructor
  · intro j b
    let S := receipts I π b.val j.val
    have hj : j ∉ S := fun hi => (lt_irrefl _) (mem_receipts.mp hi).1
    have h := hfit ((insert j S).image π)
    rw [sum_size_image I π x, sum_size_image I π I.size,
      Finset.sum_insert hj, Finset.sum_insert hj] at h
    change (∑ i ∈ S, x (π i)) + x (π j) ≤ 1 ↔ _
    rw [hload]
    rwa [add_comm (x (π j)), add_comm (I.size (π j))] at h
  · intro j b c hbc
    rw [hload, hload] at hbc
    let S := receipts I π b.val j.val
    let T := receipts I π c.val j.val
    have h := hstrict (S.image π) (T.image π) (by simpa only [sum_size_image] using hbc)
    simpa only [sum_size_image] using h
  · intro j b c hbc heq
    let S := receipts I π b.val j.val
    let T := receipts I π c.val j.val
    have hh : (∑ i ∈ S, I.size (π i)) = ∑ i ∈ T, I.size (π i) :=
      (hload j b).symm.trans (heq.trans (hload j c))
    obtain ⟨i, hi, hfirst⟩ := earlier_bin_has_earlier_receipt I π j.val j.isLt.le b c hbc
    have hiT : i ∉ T := by
      intro h
      exact (lt_irrefl _) (hfirst i h)
    have hlt := rankWeights_sum_lt_of_leading S T i hi hiT (fun k hk => hfirst k (Finset.mem_sdiff.mp hk).1)
    have hW : (↑(∑ i ∈ T, rankWeights I.n i) : ℝ) < ↑(∑ i ∈ S, rankWeights I.n i) := by exact_mod_cast hlt
    change (∑ i ∈ T, x (π i)) < ∑ i ∈ S, x (π i)
    rw [hsum, hsum, hh]
    exact add_lt_add_left (mul_lt_mul_of_pos_left hW hβ) _

/-- The dyadic refinement has genuinely distinct subset sums. Strict
comparisons of the old subset sums are used only when those sums differ;
for old ties the first differing clock rank determines the sign. -/
theorem distinct_ranked_subset_sums (I : Instance) (π : Order I) (x : Label I → ℝ) (α β : ℝ)
    (hβ : 0 < β)
    (hForm : ∀ a : Label I, x a = α * I.size a + β * (rankWeights I.n (π.symm a) : ℝ))
    (hstrict : ∀ S T : Finset (Label I), (∑ a ∈ S, I.size a) < (∑ a ∈ T, I.size a) →
      (∑ a ∈ S, x a) < ∑ a ∈ T, x a) :
    Function.Injective (fun S : Finset (Label I) => ∑ a ∈ S, x a) := by
  classical
  intro S T he
  have ho : (∑ a ∈ S, I.size a) = ∑ a ∈ T, I.size a := by
    apply le_antisymm
    · exact le_of_not_gt (fun h => (ne_of_lt (hstrict T S h)) he.symm)
    · exact le_of_not_gt (fun h => (ne_of_lt (hstrict S T h)) he)
  have hFormSum (U : Finset (Label I)) : (∑ a ∈ U, x a) =
      α * (∑ a ∈ U, I.size a) + β * ↑(∑ i ∈ U.image π.symm, rankWeights I.n i) := by
    simp_rw [hForm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Nat.cast_sum]
    rw [Finset.sum_image (fun _ _ _ _ ha => π.symm.injective ha)]
  change (∑ a ∈ S, x a) = ∑ a ∈ T, x a at he
  rw [hFormSum, hFormSum, ho] at he
  have hsum : (∑ i ∈ S.image π.symm, rankWeights I.n i) = ∑ i ∈ T.image π.symm, rankWeights I.n i := by
    exact_mod_cast (mul_left_cancel₀ (ne_of_gt hβ) (add_left_cancel he))
  have hST := rankWeights_sum_injective I.n hsum
  have hmap (U : Finset (Label I)) : (U.image π.symm).image π = U := by simp [Finset.image_image]
  rw [← hmap S, ← hmap T, hST]

end BFAbsolute.DosaSgall
