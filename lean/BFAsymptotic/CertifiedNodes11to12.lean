import BFAsymptotic.ArchivedNodeSpec
import BFAsymptotic.CachedNode11Cert
import BFAsymptotic.CachedNode12Cert

namespace BFAsymptotic.Bellman
open ExactNode

theorem certified_nodes_11_to_12 (i : ℕ) (hl : 10 ≤ i) (hr : i < 12) : ArchivedNodeProof i := by
  have he : i = 10 ∨ i = 11 := by omega
  rcases he with rfl | rfl
  · exact CachedNode11.node_exact replicaScale
  · exact CachedNode12.node_exact replicaScale

/-- Append the exact certified block without rerunning an earlier block.
All entries retain the same type and thus the same settlement. -/
theorem node_prefix12_of_prefix10 (h : ∀ i < 10, ArchivedNodeProof i) : ∀ i < 12, ArchivedNodeProof i := by
  intro i hi
  by_cases hh : i < 10
  · exact h i hh
  · exact certified_nodes_11_to_12 i (Nat.le_of_not_gt hh) hi

end BFAsymptotic.Bellman
