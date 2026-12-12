import BFAsymptotic.ArchivedNodeSpec
import BFAsymptotic.CachedNode18Cert

namespace BFAsymptotic.Bellman

/-- Exact signed archived expectation at 18 tiers with the fixed settlement. -/
theorem certified_node_18 : ArchivedNodeProof 17 :=
  ExactNode.CachedNode18.node_exact replicaScale

end BFAsymptotic.Bellman
