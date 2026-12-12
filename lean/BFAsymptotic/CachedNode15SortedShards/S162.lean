import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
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

theorem checked_S162 (b : ℕ) (hl : 1134 ≤ b) (hh : b < 1141) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1134 ∨ b = 1135 ∨ b = 1136 ∨ b = 1137 ∨ b = 1138 ∨ b = 1139 ∨ b = 1140 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1134
  · exact block_1135
  · exact block_1136
  · exact block_1137
  · exact block_1138
  · exact block_1139
  · exact block_1140

end BFAsymptotic.ExactNode.CachedNode15Sorted
