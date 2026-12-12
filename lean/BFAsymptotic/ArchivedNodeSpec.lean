import BFAsymptotic.CutoffLaw
import BFAsymptotic.NodeLowArchive
import BFAsymptotic.ArchivedArithmetic

namespace BFAsymptotic.Bellman
open TierKey

/-- Common exact signed interpolation obligation. The archive index is
zero-based; its tier count is one more. The cutoff and terminal settlement
are identical at every index, including the extrapolation target. -/
def ArchivedNodeProof (i : ℕ) : Prop :=
  nodeAverage 22 3 (i+1) replicaScale (fastSettlement Archive.lowLookup) rate =
    let (L,A,C) := ArchivedArithmetic.rawNode i
    A-rate*L+C

end BFAsymptotic.Bellman
