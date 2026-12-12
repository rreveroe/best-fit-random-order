import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2691 : block 2691 = true := by decide +kernel
private theorem block_2692 : block 2692 = true := by decide +kernel
private theorem block_2693 : block 2693 = true := by decide +kernel
private theorem block_2694 : block 2694 = true := by decide +kernel
private theorem block_2695 : block 2695 = true := by decide +kernel
private theorem block_2696 : block 2696 = true := by decide +kernel
private theorem block_2697 : block 2697 = true := by decide +kernel
private theorem block_2698 : block 2698 = true := by decide +kernel
private theorem block_2699 : block 2699 = true := by decide +kernel

theorem checked_S299 (b : ℕ) (hl : 2691 ≤ b) (hh : b < 2700) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2691 ∨ b = 2692 ∨ b = 2693 ∨ b = 2694 ∨ b = 2695 ∨ b = 2696 ∨ b = 2697 ∨ b = 2698 ∨ b = 2699 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2691
  · exact block_2692
  · exact block_2693
  · exact block_2694
  · exact block_2695
  · exact block_2696
  · exact block_2697
  · exact block_2698
  · exact block_2699

end BFAsymptotic.ExactNode.CachedNode16
