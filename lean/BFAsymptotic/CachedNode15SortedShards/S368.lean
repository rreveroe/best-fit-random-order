import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2576 : block 2576 = true := by decide +kernel
private theorem block_2577 : block 2577 = true := by decide +kernel
private theorem block_2578 : block 2578 = true := by decide +kernel
private theorem block_2579 : block 2579 = true := by decide +kernel
private theorem block_2580 : block 2580 = true := by decide +kernel
private theorem block_2581 : block 2581 = true := by decide +kernel
private theorem block_2582 : block 2582 = true := by decide +kernel

theorem checked_S368 (b : ℕ) (hl : 2576 ≤ b) (hh : b < 2583) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2576 ∨ b = 2577 ∨ b = 2578 ∨ b = 2579 ∨ b = 2580 ∨ b = 2581 ∨ b = 2582 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2576
  · exact block_2577
  · exact block_2578
  · exact block_2579
  · exact block_2580
  · exact block_2581
  · exact block_2582

end BFAsymptotic.ExactNode.CachedNode15Sorted
