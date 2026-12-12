import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1106 : block 1106 = true := by decide +kernel
private theorem block_1107 : block 1107 = true := by decide +kernel
private theorem block_1108 : block 1108 = true := by decide +kernel
private theorem block_1109 : block 1109 = true := by decide +kernel
private theorem block_1110 : block 1110 = true := by decide +kernel
private theorem block_1111 : block 1111 = true := by decide +kernel
private theorem block_1112 : block 1112 = true := by decide +kernel

theorem checked_S158 (b : ℕ) (hl : 1106 ≤ b) (hh : b < 1113) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1106 ∨ b = 1107 ∨ b = 1108 ∨ b = 1109 ∨ b = 1110 ∨ b = 1111 ∨ b = 1112 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1106
  · exact block_1107
  · exact block_1108
  · exact block_1109
  · exact block_1110
  · exact block_1111
  · exact block_1112

end BFAsymptotic.ExactNode.CachedNode15Sorted
