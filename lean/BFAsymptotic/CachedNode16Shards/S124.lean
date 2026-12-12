import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1116 : block 1116 = true := by decide +kernel
private theorem block_1117 : block 1117 = true := by decide +kernel
private theorem block_1118 : block 1118 = true := by decide +kernel
private theorem block_1119 : block 1119 = true := by decide +kernel
private theorem block_1120 : block 1120 = true := by decide +kernel
private theorem block_1121 : block 1121 = true := by decide +kernel
private theorem block_1122 : block 1122 = true := by decide +kernel
private theorem block_1123 : block 1123 = true := by decide +kernel
private theorem block_1124 : block 1124 = true := by decide +kernel

theorem checked_S124 (b : ℕ) (hl : 1116 ≤ b) (hh : b < 1125) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1116 ∨ b = 1117 ∨ b = 1118 ∨ b = 1119 ∨ b = 1120 ∨ b = 1121 ∨ b = 1122 ∨ b = 1123 ∨ b = 1124 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1116
  · exact block_1117
  · exact block_1118
  · exact block_1119
  · exact block_1120
  · exact block_1121
  · exact block_1122
  · exact block_1123
  · exact block_1124

end BFAsymptotic.ExactNode.CachedNode16
