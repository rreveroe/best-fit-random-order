import BFAsymptotic.NodePilot
import BFAsymptotic.PackedNode2Cert
import BFAsymptotic.PackedNode3Cert
import BFAsymptotic.PackedNode4Cert
import BFAsymptotic.PackedNode5Cert
import BFAsymptotic.CachedNode6Cert
import BFAsymptotic.CachedNode7Cert
import BFAsymptotic.CachedNode8Cert
import BFAsymptotic.ReplicaNodeAssembly

namespace BFAsymptotic.Bellman
open ExactNode

/-- The first eight exact signed archived expectations, in the common
interface of the final interpolation. This does not assert any later row. -/
theorem archived_nodes_prefix (i : ℕ) (hi : i < 8) : ArchivedNodeProof i := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Pilot.first_node replicaScale
  · exact PackedNode2.node_exact replicaScale
  · exact PackedNode3.node_exact replicaScale
  · exact PackedNode4.node_exact replicaScale
  · exact PackedNode5.node_exact replicaScale
  · exact CachedNode6.node_exact replicaScale
  · exact CachedNode7.node_exact replicaScale
  · exact CachedNode8.node_exact replicaScale

/-- Only the remaining archived equalities are conditional. -/
theorem cycle_gap_of_remaining_nodes (h : ∀ i, 8 ≤ i → i < 22 → ArchivedNodeProof i) :
    ∃ q : CycleLaw ReplicaReturn, (∀ u, q.weight u = prefixWeight replicaLetterLaw u.val) ∧
      (258979/100000000000 : ℝ) < q.average (fun u => returnGain u-(49/138 : ℝ)*returnTime u) := by
  apply cycle_gap_of_certified_nodes
  intro i hi
  by_cases hsmall : i < 8
  · exact archived_nodes_prefix i hsmall
  · exact h i (Nat.le_of_not_gt hsmall) hi

end BFAsymptotic.Bellman
