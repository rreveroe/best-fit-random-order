import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1130 : block 1130 = true := by decide +kernel
private theorem block_1131 : block 1131 = true := by decide +kernel
private theorem block_1132 : block 1132 = true := by decide +kernel
private theorem block_1133 : block 1133 = true := by decide +kernel
private theorem block_1134 : block 1134 = true := by decide +kernel
private theorem block_1135 : block 1135 = true := by decide +kernel
private theorem block_1136 : block 1136 = true := by decide +kernel
private theorem block_1137 : block 1137 = true := by decide +kernel
private theorem block_1138 : block 1138 = true := by decide +kernel
private theorem block_1139 : block 1139 = true := by decide +kernel

theorem checked_S113 (b : ℕ) (hl : 1130 ≤ b) (hh : b < 1140) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 1130 ∨ b = 1131 ∨ b = 1132 ∨ b = 1133 ∨ b = 1134 ∨ b = 1135 ∨ b = 1136 ∨ b = 1137 ∨ b = 1138 ∨ b = 1139 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1130
  · exact block_1131
  · exact block_1132
  · exact block_1133
  · exact block_1134
  · exact block_1135
  · exact block_1136
  · exact block_1137
  · exact block_1138
  · exact block_1139

end BFAsymptotic.ExactNode.CachedNode11
