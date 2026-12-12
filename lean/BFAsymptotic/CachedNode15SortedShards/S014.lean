import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_98 : block 98 = true := by decide +kernel
private theorem block_99 : block 99 = true := by decide +kernel
private theorem block_100 : block 100 = true := by decide +kernel
private theorem block_101 : block 101 = true := by decide +kernel
private theorem block_102 : block 102 = true := by decide +kernel
private theorem block_103 : block 103 = true := by decide +kernel
private theorem block_104 : block 104 = true := by decide +kernel

theorem checked_S014 (b : ℕ) (hl : 98 ≤ b) (hh : b < 105) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 98 ∨ b = 99 ∨ b = 100 ∨ b = 101 ∨ b = 102 ∨ b = 103 ∨ b = 104 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_98
  · exact block_99
  · exact block_100
  · exact block_101
  · exact block_102
  · exact block_103
  · exact block_104

end BFAsymptotic.ExactNode.CachedNode15Sorted
