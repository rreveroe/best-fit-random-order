import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3297 : block 3297 = true := by decide +kernel
private theorem block_3298 : block 3298 = true := by decide +kernel
private theorem block_3299 : block 3299 = true := by decide +kernel
private theorem block_3300 : block 3300 = true := by decide +kernel
private theorem block_3301 : block 3301 = true := by decide +kernel
private theorem block_3302 : block 3302 = true := by decide +kernel
private theorem block_3303 : block 3303 = true := by decide +kernel

theorem checked_S471 (b : ℕ) (hl : 3297 ≤ b) (hh : b < 3304) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3297 ∨ b = 3298 ∨ b = 3299 ∨ b = 3300 ∨ b = 3301 ∨ b = 3302 ∨ b = 3303 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3297
  · exact block_3298
  · exact block_3299
  · exact block_3300
  · exact block_3301
  · exact block_3302
  · exact block_3303

end BFAsymptotic.ExactNode.CachedNode15Sorted
