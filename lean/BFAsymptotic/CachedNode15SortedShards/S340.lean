import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2380 : block 2380 = true := by decide +kernel
private theorem block_2381 : block 2381 = true := by decide +kernel
private theorem block_2382 : block 2382 = true := by decide +kernel
private theorem block_2383 : block 2383 = true := by decide +kernel
private theorem block_2384 : block 2384 = true := by decide +kernel
private theorem block_2385 : block 2385 = true := by decide +kernel
private theorem block_2386 : block 2386 = true := by decide +kernel

theorem checked_S340 (b : ℕ) (hl : 2380 ≤ b) (hh : b < 2387) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2380 ∨ b = 2381 ∨ b = 2382 ∨ b = 2383 ∨ b = 2384 ∨ b = 2385 ∨ b = 2386 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2380
  · exact block_2381
  · exact block_2382
  · exact block_2383
  · exact block_2384
  · exact block_2385
  · exact block_2386

end BFAsymptotic.ExactNode.CachedNode15Sorted
