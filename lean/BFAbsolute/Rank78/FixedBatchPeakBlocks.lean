import BFAbsolute.Rank78.FixedBatchPeakArithmetic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

namespace BFAbsolute.Rank78.FixedBatch

private theorem sum_range_list (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,Finset.sum_range_succ,ih]; simp

/-- Clear the denominators in the three-class formula before adding. -/
def tripleTerm (p : Shape) (i j l : ℕ) : ℕ :=
  p.firstCount.choose i * p.twoCount.choose j * p.minusCount.choose l *
    (p.firstStep*i+2*j-2*l) * (i+j+l-1).factorial * (p.size-(i+j+l)).factorial

def tripleNumerator (p : Shape) : ℕ :=
  ∑ i ∈ Finset.range (p.firstCount+1), ∑ j ∈ Finset.range (p.twoCount+1),
    ∑ l ∈ Finset.range (p.minusCount+1), tripleTerm p i j l

private theorem weighted_at_size (p : Shape) (r : ℕ) :
    excessOfSizeWith Nat.choose p r * (r-1).factorial * (p.size-r).factorial =
      ∑ i ∈ Finset.range (p.firstCount+1), ∑ j ∈ Finset.range (p.twoCount+1),
        if i+j ≤ r then tripleTerm p i j (r-(i+j)) else 0 := by
  simp only [excessOfSizeWith,sum_range_list,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i+j ≤ r
  · rw [if_pos h, if_pos h]
    unfold tripleTerm
    rw [Nat.add_sub_of_le h]
    split_ifs with hz
    · rw [hz]
      simp
    · ac_rfl
  · simp [h]

private theorem sum_force_cardinality (p : Shape) {i j : ℕ} (hi : i ≤ p.firstCount) (hj : j ≤ p.twoCount) :
    (∑ r ∈ Finset.range (p.size+1), if i+j ≤ r then tripleTerm p i j (r-(i+j)) else 0) =
      ∑ l ∈ Finset.range (p.minusCount+1), tripleTerm p i j l := by
  let F := (Finset.range (p.size+1)).filter fun r => i+j ≤ r ∧ r-(i+j) ≤ p.minusCount
  let f (r : ℕ) := if i+j ≤ r then tripleTerm p i j (r-(i+j)) else 0
  have hsub : F ⊆ Finset.range (p.size+1) := Finset.filter_subset _ _
  rw [show (∑ r ∈ Finset.range (p.size+1), f r) = ∑ r ∈ F, f r from
    (Finset.sum_subset hsub (fun r hr hn => by
      by_cases h : i+j ≤ r
      · have hc : p.minusCount < r-(i+j) := by
          apply lt_of_not_ge
          intro h'
          exact hn (Finset.mem_filter.mpr ⟨hr,h,h'⟩)
        simp [f,h,tripleTerm,Nat.choose_eq_zero_of_lt hc]
      · simp [f,h])).symm]
  apply Finset.sum_bij (fun r _ => r-(i+j))
  · intro r hr
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hr).2.2)
  · intro r hr s hs he
    have h₁ := (Finset.mem_filter.mp hr).2.1
    have h₂ := (Finset.mem_filter.mp hs).2.1
    omega
  · intro l hl
    have hl' : l ≤ p.minusCount := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
    refine ⟨i+j+l,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, by omega⟩,by omega⟩
    unfold Shape.size
    omega
  · intro r hr
    exact if_pos (Finset.mem_filter.mp hr).2.1

/-- The computable schedule covers the same labelled subsets, merely grouped
by their cardinality. The all-empty cardinality contributes zero. -/
theorem tripleNumerator_eq_block (p : Shape) :
    tripleNumerator p = weightedBlockWith Nat.choose p 0 (p.size+1) := by
  unfold weightedBlockWith tripleNumerator
  simp only [sum_range_list,zero_add,weighted_at_size]
  rw [Finset.sum_comm (s := Finset.range (p.size+1)) (t := Finset.range (p.firstCount+1))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm (s := Finset.range (p.size+1)) (t := Finset.range (p.twoCount+1))]
  apply Finset.sum_congr rfl
  intro j hj
  exact (sum_force_cardinality p (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).symm

/-- Composition theorem for contiguous natural-number intervals. Certify
small blocks separately; row assembly only uses addition. -/
theorem block_append (bin : ℕ → ℕ → ℕ) (p : Shape) (lo a b : ℕ) :
    weightedBlockWith bin p lo (a+b) =
      weightedBlockWith bin p lo a + weightedBlockWith bin p (lo+a) b := by
  simp only [weightedBlockWith,sum_range_list]
  rw [Finset.sum_range_add]
  simp only [Nat.add_assoc]

/-- The sole cardinality omitted from the generated intervals is the empty
subset, whose positive score is exactly zero. -/
theorem block_zero_card (p : Shape) : weightedBlockWith Nat.choose p 0 1 = 0 := by
  simp only [weightedBlockWith, sum_range_list, zero_add, Finset.sum_range_one, weighted_at_size]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  split_ifs with h
  · have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    simp [hi,hj,tripleTerm]
  · rfl

end BFAbsolute.Rank78.FixedBatch
