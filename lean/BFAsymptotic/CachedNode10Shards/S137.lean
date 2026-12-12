import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1096 : block 1096 = true := by decide +kernel
private theorem block_1097 : block 1097 = true := by decide +kernel
private theorem block_1098 : block 1098 = true := by decide +kernel
private theorem block_1099 : block 1099 = true := by decide +kernel
private theorem block_1100 : block 1100 = true := by decide +kernel
private theorem block_1101 : block 1101 = true := by decide +kernel
private theorem block_1102 : block 1102 = true := by decide +kernel
private theorem block_1103 : block 1103 = true := by decide +kernel

theorem checked_S137 (b : ℕ) (hl : 1096 ≤ b) (hh : b < 1104) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 1096 ∨ b = 1097 ∨ b = 1098 ∨ b = 1099 ∨ b = 1100 ∨ b = 1101 ∨ b = 1102 ∨ b = 1103 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1096
  · exact block_1097
  · exact block_1098
  · exact block_1099
  · exact block_1100
  · exact block_1101
  · exact block_1102
  · exact block_1103

end BFAsymptotic.ExactNode.CachedNode10
