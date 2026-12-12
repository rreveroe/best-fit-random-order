import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1155 : block 1155 = true := by decide +kernel
private theorem block_1156 : block 1156 = true := by decide +kernel
private theorem block_1157 : block 1157 = true := by decide +kernel
private theorem block_1158 : block 1158 = true := by decide +kernel
private theorem block_1159 : block 1159 = true := by decide +kernel
private theorem block_1160 : block 1160 = true := by decide +kernel
private theorem block_1161 : block 1161 = true := by decide +kernel

theorem checked_S165 (b : ℕ) (hl : 1155 ≤ b) (hh : b < 1162) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1155 ∨ b = 1156 ∨ b = 1157 ∨ b = 1158 ∨ b = 1159 ∨ b = 1160 ∨ b = 1161 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1155
  · exact block_1156
  · exact block_1157
  · exact block_1158
  · exact block_1159
  · exact block_1160
  · exact block_1161

end BFAsymptotic.ExactNode.CachedNode15Sorted
