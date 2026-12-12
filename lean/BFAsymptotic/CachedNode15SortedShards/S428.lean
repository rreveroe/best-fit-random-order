import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2996 : block 2996 = true := by decide +kernel
private theorem block_2997 : block 2997 = true := by decide +kernel
private theorem block_2998 : block 2998 = true := by decide +kernel
private theorem block_2999 : block 2999 = true := by decide +kernel
private theorem block_3000 : block 3000 = true := by decide +kernel
private theorem block_3001 : block 3001 = true := by decide +kernel
private theorem block_3002 : block 3002 = true := by decide +kernel

theorem checked_S428 (b : ℕ) (hl : 2996 ≤ b) (hh : b < 3003) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2996 ∨ b = 2997 ∨ b = 2998 ∨ b = 2999 ∨ b = 3000 ∨ b = 3001 ∨ b = 3002 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2996
  · exact block_2997
  · exact block_2998
  · exact block_2999
  · exact block_3000
  · exact block_3001
  · exact block_3002

end BFAsymptotic.ExactNode.CachedNode15Sorted
