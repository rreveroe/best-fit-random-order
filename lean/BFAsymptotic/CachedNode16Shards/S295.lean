import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2655 : block 2655 = true := by decide +kernel
private theorem block_2656 : block 2656 = true := by decide +kernel
private theorem block_2657 : block 2657 = true := by decide +kernel
private theorem block_2658 : block 2658 = true := by decide +kernel
private theorem block_2659 : block 2659 = true := by decide +kernel
private theorem block_2660 : block 2660 = true := by decide +kernel
private theorem block_2661 : block 2661 = true := by decide +kernel
private theorem block_2662 : block 2662 = true := by decide +kernel
private theorem block_2663 : block 2663 = true := by decide +kernel

theorem checked_S295 (b : ℕ) (hl : 2655 ≤ b) (hh : b < 2664) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2655 ∨ b = 2656 ∨ b = 2657 ∨ b = 2658 ∨ b = 2659 ∨ b = 2660 ∨ b = 2661 ∨ b = 2662 ∨ b = 2663 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2655
  · exact block_2656
  · exact block_2657
  · exact block_2658
  · exact block_2659
  · exact block_2660
  · exact block_2661
  · exact block_2662
  · exact block_2663

end BFAsymptotic.ExactNode.CachedNode16
