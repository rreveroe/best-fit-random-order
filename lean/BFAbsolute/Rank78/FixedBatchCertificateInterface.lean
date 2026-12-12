import BFAbsolute.Rank78.FixedBatchPeakBlocks

namespace BFAbsolute.Rank78.FixedBatch

/-- A certificate identifies the exact interval and the exact untrusted sum
that has been checked by Lean. Its sole proof field is the mathematical
sum, not a tolerance or a bound on a computation implemented elsewhere. -/
structure RangeSum (p : Shape) (lo len value : ℕ) : Prop where
  eq_sum : weightedBlockWith Nat.choose p lo len = value

theorem RangeSum.of_fast {p : Shape} {lo len value : ℕ}
    (h : weightedBlockWith Nat.fast_choose p lo len = value) : RangeSum p lo len value :=
  ⟨(weightedBlock_fast_eq p lo len).symm.trans h⟩

/-- Adjacency is in the premise type. Gaps, overlaps, a swapped table,
and incorrect arithmetic totals therefore do not compose. -/
theorem RangeSum.append {p : Shape} {lo a b x y : ℕ} (ha : RangeSum p lo a x)
    (hb : RangeSum p (lo+a) b y) : RangeSum p lo (a+b) (x+y) := by
  constructor
  rw [block_append,ha.eq_sum,hb.eq_sum]

/-- An aggregate starts at one and includes exactly the last possible
cardinality. The empty subset is handled separately in the kernel. -/
theorem RangeSum.numerator_eq {p : Shape} {x : ℕ} (h : RangeSum p 1 p.size x) : tripleNumerator p = x := by
  rw [tripleNumerator_eq_block, Nat.add_comm p.size 1, block_append, block_zero_card, zero_add]
  exact h.eq_sum

end BFAbsolute.Rank78.FixedBatch
