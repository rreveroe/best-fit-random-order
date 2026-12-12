import BFAsymptotic.ArchivedNodeSpec
import BFAsymptotic.CachedNode9Cert
import BFAsymptotic.CachedNode10Cert

namespace BFAsymptotic.Bellman
open ExactNode

theorem certified_nodes_9_to_10 (i : ℕ) (hl : 8 ≤ i) (hr : i < 10) : ArchivedNodeProof i := by
  have he : i = 8 ∨ i = 9 := by omega
  rcases he with rfl | rfl
  · exact CachedNode9.node_exact replicaScale
  · exact CachedNode10.node_exact replicaScale

/-- Splice checked blocks into the exact required index range. Leaves not
yet checked remain premises; they are not represented by zeroes. -/
theorem node_prefix10_of_prefix8 (h : ∀ i < 8, ArchivedNodeProof i) : ∀ i < 10, ArchivedNodeProof i := by
  intro i hi
  by_cases hh : i < 8
  · exact h i hh
  · exact certified_nodes_9_to_10 i (Nat.le_of_not_gt hh) hi

end BFAsymptotic.Bellman
