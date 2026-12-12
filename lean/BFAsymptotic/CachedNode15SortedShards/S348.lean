import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2436 : block 2436 = true := by decide +kernel
private theorem block_2437 : block 2437 = true := by decide +kernel
private theorem block_2438 : block 2438 = true := by decide +kernel
private theorem block_2439 : block 2439 = true := by decide +kernel
private theorem block_2440 : block 2440 = true := by decide +kernel
private theorem block_2441 : block 2441 = true := by decide +kernel
private theorem block_2442 : block 2442 = true := by decide +kernel

theorem checked_S348 (b : ℕ) (hl : 2436 ≤ b) (hh : b < 2443) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2436 ∨ b = 2437 ∨ b = 2438 ∨ b = 2439 ∨ b = 2440 ∨ b = 2441 ∨ b = 2442 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2436
  · exact block_2437
  · exact block_2438
  · exact block_2439
  · exact block_2440
  · exact block_2441
  · exact block_2442

end BFAsymptotic.ExactNode.CachedNode15Sorted
