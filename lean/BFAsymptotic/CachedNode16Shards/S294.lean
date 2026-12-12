import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2646 : block 2646 = true := by decide +kernel
private theorem block_2647 : block 2647 = true := by decide +kernel
private theorem block_2648 : block 2648 = true := by decide +kernel
private theorem block_2649 : block 2649 = true := by decide +kernel
private theorem block_2650 : block 2650 = true := by decide +kernel
private theorem block_2651 : block 2651 = true := by decide +kernel
private theorem block_2652 : block 2652 = true := by decide +kernel
private theorem block_2653 : block 2653 = true := by decide +kernel
private theorem block_2654 : block 2654 = true := by decide +kernel

theorem checked_S294 (b : ℕ) (hl : 2646 ≤ b) (hh : b < 2655) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2646 ∨ b = 2647 ∨ b = 2648 ∨ b = 2649 ∨ b = 2650 ∨ b = 2651 ∨ b = 2652 ∨ b = 2653 ∨ b = 2654 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2646
  · exact block_2647
  · exact block_2648
  · exact block_2649
  · exact block_2650
  · exact block_2651
  · exact block_2652
  · exact block_2653
  · exact block_2654

end BFAsymptotic.ExactNode.CachedNode16
