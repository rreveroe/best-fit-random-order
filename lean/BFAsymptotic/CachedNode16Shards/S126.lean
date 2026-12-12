import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1134 : block 1134 = true := by decide +kernel
private theorem block_1135 : block 1135 = true := by decide +kernel
private theorem block_1136 : block 1136 = true := by decide +kernel
private theorem block_1137 : block 1137 = true := by decide +kernel
private theorem block_1138 : block 1138 = true := by decide +kernel
private theorem block_1139 : block 1139 = true := by decide +kernel
private theorem block_1140 : block 1140 = true := by decide +kernel
private theorem block_1141 : block 1141 = true := by decide +kernel
private theorem block_1142 : block 1142 = true := by decide +kernel

theorem checked_S126 (b : ℕ) (hl : 1134 ≤ b) (hh : b < 1143) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1134 ∨ b = 1135 ∨ b = 1136 ∨ b = 1137 ∨ b = 1138 ∨ b = 1139 ∨ b = 1140 ∨ b = 1141 ∨ b = 1142 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1134
  · exact block_1135
  · exact block_1136
  · exact block_1137
  · exact block_1138
  · exact block_1139
  · exact block_1140
  · exact block_1141
  · exact block_1142

end BFAsymptotic.ExactNode.CachedNode16
