import BFAsymptotic.ArchivedNodeSpec
import BFAsymptotic.CachedNode17Cert

namespace BFAsymptotic.Bellman

/-- Exact signed archived expectation at 17 tiers with the fixed settlement. -/
theorem certified_node_17 : ArchivedNodeProof 16 :=
  ExactNode.CachedNode17.node_exact replicaScale

end BFAsymptotic.Bellman
