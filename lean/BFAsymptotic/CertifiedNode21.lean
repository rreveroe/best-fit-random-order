import BFAsymptotic.ArchivedNodeSpec
import BFAsymptotic.CachedNode21Cert

namespace BFAsymptotic.Bellman

/-- Exact signed archived expectation at 21 tiers with the fixed settlement. -/
theorem certified_node_21 : ArchivedNodeProof 20 :=
  ExactNode.CachedNode21.node_exact replicaScale

end BFAsymptotic.Bellman
