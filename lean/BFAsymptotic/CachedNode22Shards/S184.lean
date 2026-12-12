import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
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
private theorem block_2583 : block 2583 = true := by decide +kernel
private theorem block_2584 : block 2584 = true := by decide +kernel
private theorem block_2585 : block 2585 = true := by decide +kernel
private theorem block_2586 : block 2586 = true := by decide +kernel
private theorem block_2587 : block 2587 = true := by decide +kernel
private theorem block_2588 : block 2588 = true := by decide +kernel
private theorem block_2589 : block 2589 = true := by decide +kernel

theorem checked_S184 (b : ℕ) (hl : 2576 ≤ b) (hh : b < 2590) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2576 ∨ b = 2577 ∨ b = 2578 ∨ b = 2579 ∨ b = 2580 ∨ b = 2581 ∨ b = 2582 ∨ b = 2583 ∨ b = 2584 ∨ b = 2585 ∨ b = 2586 ∨ b = 2587 ∨ b = 2588 ∨ b = 2589 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2576
  · exact block_2577
  · exact block_2578
  · exact block_2579
  · exact block_2580
  · exact block_2581
  · exact block_2582
  · exact block_2583
  · exact block_2584
  · exact block_2585
  · exact block_2586
  · exact block_2587
  · exact block_2588
  · exact block_2589

end BFAsymptotic.ExactNode.CachedNode22
