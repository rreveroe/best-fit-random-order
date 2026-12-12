import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1048 : block 1048 = true := by decide +kernel
private theorem block_1049 : block 1049 = true := by decide +kernel
private theorem block_1050 : block 1050 = true := by decide +kernel
private theorem block_1051 : block 1051 = true := by decide +kernel
private theorem block_1052 : block 1052 = true := by decide +kernel
private theorem block_1053 : block 1053 = true := by decide +kernel
private theorem block_1054 : block 1054 = true := by decide +kernel
private theorem block_1055 : block 1055 = true := by decide +kernel

theorem checked_S131 (b : ℕ) (hl : 1048 ≤ b) (hh : b < 1056) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 1048 ∨ b = 1049 ∨ b = 1050 ∨ b = 1051 ∨ b = 1052 ∨ b = 1053 ∨ b = 1054 ∨ b = 1055 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1048
  · exact block_1049
  · exact block_1050
  · exact block_1051
  · exact block_1052
  · exact block_1053
  · exact block_1054
  · exact block_1055

end BFAsymptotic.ExactNode.CachedNode10
