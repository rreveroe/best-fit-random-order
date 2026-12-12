import BFAsymptotic.ArchivedNodeSpec
import BFAsymptotic.CachedNode16Cert

namespace BFAsymptotic.Bellman

/-- Exact signed archived expectation at 16 tiers with the fixed settlement. -/
theorem certified_node_16 : ArchivedNodeProof 15 :=
  ExactNode.CachedNode16.node_exact replicaScale

end BFAsymptotic.Bellman
