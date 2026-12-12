import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1113 : block 1113 = true := by decide +kernel
private theorem block_1114 : block 1114 = true := by decide +kernel
private theorem block_1115 : block 1115 = true := by decide +kernel
private theorem block_1116 : block 1116 = true := by decide +kernel
private theorem block_1117 : block 1117 = true := by decide +kernel
private theorem block_1118 : block 1118 = true := by decide +kernel
private theorem block_1119 : block 1119 = true := by decide +kernel

theorem checked_S159 (b : ℕ) (hl : 1113 ≤ b) (hh : b < 1120) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1113 ∨ b = 1114 ∨ b = 1115 ∨ b = 1116 ∨ b = 1117 ∨ b = 1118 ∨ b = 1119 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1113
  · exact block_1114
  · exact block_1115
  · exact block_1116
  · exact block_1117
  · exact block_1118
  · exact block_1119

end BFAsymptotic.ExactNode.CachedNode15Sorted
