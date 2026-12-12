import Mathlib.Data.Nat.Choose.Basic

/-! Integer-only arithmetic for the fixed-batch peak tables. This core has
no dependency on real input, `PeakFunctional`, or a previous certificate. -/

namespace BFAbsolute.Rank78.FixedBatch

structure Shape where
  firstStep : ℕ
  firstCount : ℕ
  twoCount : ℕ
  minusCount : ℕ

def Shape.size (p : Shape) : ℕ := p.firstCount+p.twoCount+p.minusCount

def smallTable : Shape := ⟨3,13,78,86⟩
def highTable : Shape := ⟨4,13,72,91⟩

/-- Aggregate positive score before multiplying by the factorial weight.
The negative count is forced by the cardinality `r`. -/
def excessOfSizeWith (bin : ℕ → ℕ → ℕ) (p : Shape) (r : ℕ) : ℕ :=
  ((List.range (p.firstCount+1)).map (fun i =>
    let row := ((List.range (p.twoCount+1)).map (fun j =>
      if i+j ≤ r then
        let l := r-(i+j)
        let gain := p.firstStep*i + 2*j - 2*l
        if gain = 0 then 0 else (bin p.twoCount j)*(bin p.minusCount l)*gain
      else 0)).sum
    (bin p.firstCount i)*row)).sum

def weightedBlockWith (bin : ℕ → ℕ → ℕ) (p : Shape) (lo len : ℕ) : ℕ :=
  ((List.range len).map (fun t =>
    let r := lo+t
    (excessOfSizeWith bin p r) * (r-1).factorial * (p.size-r).factorial)).sum

/-- Only the algorithm for the binomial coefficient changes. `fast_choose`
is evaluated explicitly; correctness is a theorem from the locked mathlib. -/
theorem weightedBlock_fast_eq (p : Shape) (lo len : ℕ) :
    weightedBlockWith Nat.fast_choose p lo len = weightedBlockWith Nat.choose p lo len := by
  rw [← Nat.choose_eq_fast_choose]

end BFAbsolute.Rank78.FixedBatch
