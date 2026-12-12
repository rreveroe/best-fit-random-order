import BFAsymptotic.NodeCoverage
import BFAsymptotic.CertifiedNodesThrough17
import BFAsymptotic.CertifiedNode18
import BFAsymptotic.CertifiedNode19
import BFAsymptotic.CertifiedNode20
import BFAsymptotic.CertifiedNode21
import BFAsymptotic.CertifiedNode22

namespace BFAsymptotic.Bellman
open TierKey CycleLaw

/-- All 22 archive indices, with one fixed settlement and stop rule. -/
theorem archived_node_vector (i : Fin 22) : ArchivedNodeProof i.val := by
  by_cases h : i.val < 17
  · exact archived_nodes_through_17 _ h
  · have hi := i.isLt
    generalize i.val = n at *
    have hn : n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 := by omega
    rcases hn with rfl | rfl | rfl | rfl | rfl
    · exact certified_node_18
    · exact certified_node_19
    · exact certified_node_20
    · exact certified_node_21
    · exact certified_node_22

/-- The bound applies to the actual rational cutoff statistic, not just
its archived representation. -/
theorem replica_cutoff_gap : (258979/100000000000 : ℚ) <
    nodeAverage 22 3 256 replicaScale (fastSettlement Archive.lowLookup) rate :=
  cutoff_gap_of_node_vector archived_node_vector

/-- Unconditional strict lower bound for the actual full reference cycle. -/
theorem cycle_gain_strict :
    ∃ q : CycleLaw ReplicaReturn, (∀ u, q.weight u = prefixWeight replicaLetterLaw u.val) ∧
      (258979/100000000000 : ℝ) < q.average (fun u => returnGain u-(49/138 : ℝ)*returnTime u) :=
  cycle_gap_of_cutoff_gap replica_cutoff_gap

end BFAsymptotic.Bellman
