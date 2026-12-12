import BFAsymptotic.ArchivedNodeSpec
import BFAsymptotic.CachedNode13Cert

namespace BFAsymptotic.Bellman

/-- The exact signed archived expectation at 13 tiers under the same
fixed settlement, alphabet weights and cutoff as all other nodes. -/
theorem certified_node_13 : ArchivedNodeProof 12 :=
  ExactNode.CachedNode13.node_exact replicaScale

/-- Extend a previously certified prefix; does not certify later rows. -/
theorem node_prefix13_of_prefix12 (h : ∀ i < 12, ArchivedNodeProof i) :
    ∀ i < 13, ArchivedNodeProof i := by
  intro i hi
  by_cases hh : i < 12
  · exact h i hh
  · have he : i = 12 := by omega
    subst i
    exact certified_node_13

end BFAsymptotic.Bellman
