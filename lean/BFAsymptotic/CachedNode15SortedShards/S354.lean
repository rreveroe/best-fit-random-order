import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2478 : block 2478 = true := by decide +kernel
private theorem block_2479 : block 2479 = true := by decide +kernel
private theorem block_2480 : block 2480 = true := by decide +kernel
private theorem block_2481 : block 2481 = true := by decide +kernel
private theorem block_2482 : block 2482 = true := by decide +kernel
private theorem block_2483 : block 2483 = true := by decide +kernel
private theorem block_2484 : block 2484 = true := by decide +kernel

theorem checked_S354 (b : ℕ) (hl : 2478 ≤ b) (hh : b < 2485) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2478 ∨ b = 2479 ∨ b = 2480 ∨ b = 2481 ∨ b = 2482 ∨ b = 2483 ∨ b = 2484 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2478
  · exact block_2479
  · exact block_2480
  · exact block_2481
  · exact block_2482
  · exact block_2483
  · exact block_2484

end BFAsymptotic.ExactNode.CachedNode15Sorted
