import BFAsymptotic.ArchivedNodeSpec
import BFAsymptotic.CachedNode20Cert

namespace BFAsymptotic.Bellman

/-- Exact signed archived expectation at 20 tiers with the fixed settlement. -/
theorem certified_node_20 : ArchivedNodeProof 19 :=
  ExactNode.CachedNode20.node_exact replicaScale

end BFAsymptotic.Bellman
