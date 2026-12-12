import BFAsymptotic.ArchivedNodeSpec
import BFAsymptotic.CachedNode22Cert

namespace BFAsymptotic.Bellman

/-- Exact signed archived expectation at 22 tiers with the fixed settlement. -/
theorem certified_node_22 : ArchivedNodeProof 21 :=
  ExactNode.CachedNode22.node_exact replicaScale

end BFAsymptotic.Bellman
