import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3101 : block 3101 = true := by decide +kernel
private theorem block_3102 : block 3102 = true := by decide +kernel
private theorem block_3103 : block 3103 = true := by decide +kernel
private theorem block_3104 : block 3104 = true := by decide +kernel
private theorem block_3105 : block 3105 = true := by decide +kernel
private theorem block_3106 : block 3106 = true := by decide +kernel
private theorem block_3107 : block 3107 = true := by decide +kernel

theorem checked_S443 (b : ℕ) (hl : 3101 ≤ b) (hh : b < 3108) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3101 ∨ b = 3102 ∨ b = 3103 ∨ b = 3104 ∨ b = 3105 ∨ b = 3106 ∨ b = 3107 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3101
  · exact block_3102
  · exact block_3103
  · exact block_3104
  · exact block_3105
  · exact block_3106
  · exact block_3107

end BFAsymptotic.ExactNode.CachedNode15Sorted
