import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2457 : block 2457 = true := by decide +kernel
private theorem block_2458 : block 2458 = true := by decide +kernel
private theorem block_2459 : block 2459 = true := by decide +kernel
private theorem block_2460 : block 2460 = true := by decide +kernel
private theorem block_2461 : block 2461 = true := by decide +kernel
private theorem block_2462 : block 2462 = true := by decide +kernel
private theorem block_2463 : block 2463 = true := by decide +kernel

theorem checked_S351 (b : ℕ) (hl : 2457 ≤ b) (hh : b < 2464) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2457 ∨ b = 2458 ∨ b = 2459 ∨ b = 2460 ∨ b = 2461 ∨ b = 2462 ∨ b = 2463 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2457
  · exact block_2458
  · exact block_2459
  · exact block_2460
  · exact block_2461
  · exact block_2462
  · exact block_2463

end BFAsymptotic.ExactNode.CachedNode15Sorted
