import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3010 : block 3010 = true := by decide +kernel
private theorem block_3011 : block 3011 = true := by decide +kernel
private theorem block_3012 : block 3012 = true := by decide +kernel
private theorem block_3013 : block 3013 = true := by decide +kernel
private theorem block_3014 : block 3014 = true := by decide +kernel
private theorem block_3015 : block 3015 = true := by decide +kernel
private theorem block_3016 : block 3016 = true := by decide +kernel

theorem checked_S430 (b : ℕ) (hl : 3010 ≤ b) (hh : b < 3017) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3010 ∨ b = 3011 ∨ b = 3012 ∨ b = 3013 ∨ b = 3014 ∨ b = 3015 ∨ b = 3016 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3010
  · exact block_3011
  · exact block_3012
  · exact block_3013
  · exact block_3014
  · exact block_3015
  · exact block_3016

end BFAsymptotic.ExactNode.CachedNode15Sorted
