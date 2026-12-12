import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3003 : block 3003 = true := by decide +kernel
private theorem block_3004 : block 3004 = true := by decide +kernel
private theorem block_3005 : block 3005 = true := by decide +kernel
private theorem block_3006 : block 3006 = true := by decide +kernel
private theorem block_3007 : block 3007 = true := by decide +kernel
private theorem block_3008 : block 3008 = true := by decide +kernel
private theorem block_3009 : block 3009 = true := by decide +kernel

theorem checked_S429 (b : ℕ) (hl : 3003 ≤ b) (hh : b < 3010) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3003 ∨ b = 3004 ∨ b = 3005 ∨ b = 3006 ∨ b = 3007 ∨ b = 3008 ∨ b = 3009 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3003
  · exact block_3004
  · exact block_3005
  · exact block_3006
  · exact block_3007
  · exact block_3008
  · exact block_3009

end BFAsymptotic.ExactNode.CachedNode15Sorted
