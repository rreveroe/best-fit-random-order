import BFAsymptotic.ArchivedNodeSpec
import BFAsymptotic.CachedNode14Cert

namespace BFAsymptotic.Bellman

/-- The exact signed archived expectation at 14 tiers. -/
theorem certified_node_14 : ArchivedNodeProof 13 :=
  ExactNode.CachedNode14.node_exact replicaScale

/-- Append this node without adding premises to its exact equality. -/
theorem node_prefix14_of_prefix13 (h : ∀ i < 13, ArchivedNodeProof i) :
    ∀ i < 14, ArchivedNodeProof i := by
  intro i hi
  by_cases hh : i < 13
  · exact h i hh
  · have he : i = 13 := by omega
    subst i
    exact certified_node_14

end BFAsymptotic.Bellman
