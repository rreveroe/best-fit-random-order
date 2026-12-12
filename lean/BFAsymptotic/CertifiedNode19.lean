import BFAsymptotic.ArchivedNodeSpec
import BFAsymptotic.CachedNode19Cert

namespace BFAsymptotic.Bellman

/-- Exact signed archived expectation at 19 tiers with the fixed settlement. -/
theorem certified_node_19 : ArchivedNodeProof 18 :=
  ExactNode.CachedNode19.node_exact replicaScale

end BFAsymptotic.Bellman
