import BFAsymptotic.ReplicaNodesPrefix
import BFAsymptotic.CertifiedNodes9to10
import BFAsymptotic.CertifiedNodes11to12
import BFAsymptotic.CertifiedNode13
import BFAsymptotic.CertifiedNode14
import BFAsymptotic.CertifiedNode15
import BFAsymptotic.CertifiedNode16
import BFAsymptotic.CertifiedNode17

namespace BFAsymptotic.Bellman

/-- Reuse the existing audited blocks at the same archive indices. -/
theorem archived_nodes_through_17 (i : ℕ) (hi : i < 17) : ArchivedNodeProof i := by
  by_cases h : i < 15
  · exact node_prefix15_of_prefix14
      (node_prefix14_of_prefix13 (node_prefix13_of_prefix12
        (node_prefix12_of_prefix10 (node_prefix10_of_prefix8 archived_nodes_prefix)))) i h
  · have he : i = 15 ∨ i = 16 := by omega
    rcases he with rfl | rfl
    · exact certified_node_16
    · exact certified_node_17

end BFAsymptotic.Bellman
