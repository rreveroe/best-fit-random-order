import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2583 : block 2583 = true := by decide +kernel
private theorem block_2584 : block 2584 = true := by decide +kernel
private theorem block_2585 : block 2585 = true := by decide +kernel
private theorem block_2586 : block 2586 = true := by decide +kernel
private theorem block_2587 : block 2587 = true := by decide +kernel
private theorem block_2588 : block 2588 = true := by decide +kernel
private theorem block_2589 : block 2589 = true := by decide +kernel
private theorem block_2590 : block 2590 = true := by decide +kernel
private theorem block_2591 : block 2591 = true := by decide +kernel

theorem checked_S287 (b : ℕ) (hl : 2583 ≤ b) (hh : b < 2592) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2583 ∨ b = 2584 ∨ b = 2585 ∨ b = 2586 ∨ b = 2587 ∨ b = 2588 ∨ b = 2589 ∨ b = 2590 ∨ b = 2591 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2583
  · exact block_2584
  · exact block_2585
  · exact block_2586
  · exact block_2587
  · exact block_2588
  · exact block_2589
  · exact block_2590
  · exact block_2591

end BFAsymptotic.ExactNode.CachedNode16
