import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3108 : block 3108 = true := by decide +kernel
private theorem block_3109 : block 3109 = true := by decide +kernel
private theorem block_3110 : block 3110 = true := by decide +kernel
private theorem block_3111 : block 3111 = true := by decide +kernel
private theorem block_3112 : block 3112 = true := by decide +kernel
private theorem block_3113 : block 3113 = true := by decide +kernel
private theorem block_3114 : block 3114 = true := by decide +kernel

theorem checked_S444 (b : ℕ) (hl : 3108 ≤ b) (hh : b < 3115) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3108 ∨ b = 3109 ∨ b = 3110 ∨ b = 3111 ∨ b = 3112 ∨ b = 3113 ∨ b = 3114 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3108
  · exact block_3109
  · exact block_3110
  · exact block_3111
  · exact block_3112
  · exact block_3113
  · exact block_3114

end BFAsymptotic.ExactNode.CachedNode15Sorted
