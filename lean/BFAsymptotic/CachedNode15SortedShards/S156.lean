import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1092 : block 1092 = true := by decide +kernel
private theorem block_1093 : block 1093 = true := by decide +kernel
private theorem block_1094 : block 1094 = true := by decide +kernel
private theorem block_1095 : block 1095 = true := by decide +kernel
private theorem block_1096 : block 1096 = true := by decide +kernel
private theorem block_1097 : block 1097 = true := by decide +kernel
private theorem block_1098 : block 1098 = true := by decide +kernel

theorem checked_S156 (b : ℕ) (hl : 1092 ≤ b) (hh : b < 1099) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1092 ∨ b = 1093 ∨ b = 1094 ∨ b = 1095 ∨ b = 1096 ∨ b = 1097 ∨ b = 1098 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1092
  · exact block_1093
  · exact block_1094
  · exact block_1095
  · exact block_1096
  · exact block_1097
  · exact block_1098

end BFAsymptotic.ExactNode.CachedNode15Sorted
