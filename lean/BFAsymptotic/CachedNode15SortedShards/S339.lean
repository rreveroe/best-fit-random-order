import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2373 : block 2373 = true := by decide +kernel
private theorem block_2374 : block 2374 = true := by decide +kernel
private theorem block_2375 : block 2375 = true := by decide +kernel
private theorem block_2376 : block 2376 = true := by decide +kernel
private theorem block_2377 : block 2377 = true := by decide +kernel
private theorem block_2378 : block 2378 = true := by decide +kernel
private theorem block_2379 : block 2379 = true := by decide +kernel

theorem checked_S339 (b : ℕ) (hl : 2373 ≤ b) (hh : b < 2380) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2373 ∨ b = 2374 ∨ b = 2375 ∨ b = 2376 ∨ b = 2377 ∨ b = 2378 ∨ b = 2379 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2373
  · exact block_2374
  · exact block_2375
  · exact block_2376
  · exact block_2377
  · exact block_2378
  · exact block_2379

end BFAsymptotic.ExactNode.CachedNode15Sorted
