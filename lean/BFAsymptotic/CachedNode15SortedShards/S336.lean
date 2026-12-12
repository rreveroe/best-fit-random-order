import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2352 : block 2352 = true := by decide +kernel
private theorem block_2353 : block 2353 = true := by decide +kernel
private theorem block_2354 : block 2354 = true := by decide +kernel
private theorem block_2355 : block 2355 = true := by decide +kernel
private theorem block_2356 : block 2356 = true := by decide +kernel
private theorem block_2357 : block 2357 = true := by decide +kernel
private theorem block_2358 : block 2358 = true := by decide +kernel

theorem checked_S336 (b : ℕ) (hl : 2352 ≤ b) (hh : b < 2359) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2352 ∨ b = 2353 ∨ b = 2354 ∨ b = 2355 ∨ b = 2356 ∨ b = 2357 ∨ b = 2358 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2352
  · exact block_2353
  · exact block_2354
  · exact block_2355
  · exact block_2356
  · exact block_2357
  · exact block_2358

end BFAsymptotic.ExactNode.CachedNode15Sorted
