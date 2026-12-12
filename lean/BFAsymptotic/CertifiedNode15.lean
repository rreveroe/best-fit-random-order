import BFAsymptotic.ArchivedNodeSpec
import BFAsymptotic.CachedNode15SortedCert

namespace BFAsymptotic.Bellman

/-- The exact signed archived expectation at 15 tiers. -/
theorem certified_node_15 : ArchivedNodeProof 14 :=
  ExactNode.CachedNode15Sorted.node_exact replicaScale

/-- Append the checked equality without altering the fixed settlement. -/
theorem node_prefix15_of_prefix14 (h : ∀ i < 14, ArchivedNodeProof i) :
    ∀ i < 15, ArchivedNodeProof i := by
  intro i hi
  by_cases hh : i < 14
  · exact h i hh
  · have he : i = 14 := by omega
    subst i
    exact certified_node_15

end BFAsymptotic.Bellman
