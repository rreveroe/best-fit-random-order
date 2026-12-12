import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1120 : block 1120 = true := by decide +kernel
private theorem block_1121 : block 1121 = true := by decide +kernel
private theorem block_1122 : block 1122 = true := by decide +kernel
private theorem block_1123 : block 1123 = true := by decide +kernel
private theorem block_1124 : block 1124 = true := by decide +kernel
private theorem block_1125 : block 1125 = true := by decide +kernel
private theorem block_1126 : block 1126 = true := by decide +kernel

theorem checked_S160 (b : ℕ) (hl : 1120 ≤ b) (hh : b < 1127) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1120 ∨ b = 1121 ∨ b = 1122 ∨ b = 1123 ∨ b = 1124 ∨ b = 1125 ∨ b = 1126 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1120
  · exact block_1121
  · exact block_1122
  · exact block_1123
  · exact block_1124
  · exact block_1125
  · exact block_1126

end BFAsymptotic.ExactNode.CachedNode15Sorted
