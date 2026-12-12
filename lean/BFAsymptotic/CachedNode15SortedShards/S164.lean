import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1148 : block 1148 = true := by decide +kernel
private theorem block_1149 : block 1149 = true := by decide +kernel
private theorem block_1150 : block 1150 = true := by decide +kernel
private theorem block_1151 : block 1151 = true := by decide +kernel
private theorem block_1152 : block 1152 = true := by decide +kernel
private theorem block_1153 : block 1153 = true := by decide +kernel
private theorem block_1154 : block 1154 = true := by decide +kernel

theorem checked_S164 (b : ℕ) (hl : 1148 ≤ b) (hh : b < 1155) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1148 ∨ b = 1149 ∨ b = 1150 ∨ b = 1151 ∨ b = 1152 ∨ b = 1153 ∨ b = 1154 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1148
  · exact block_1149
  · exact block_1150
  · exact block_1151
  · exact block_1152
  · exact block_1153
  · exact block_1154

end BFAsymptotic.ExactNode.CachedNode15Sorted
