import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2632 : block 2632 = true := by decide +kernel
private theorem block_2633 : block 2633 = true := by decide +kernel
private theorem block_2634 : block 2634 = true := by decide +kernel
private theorem block_2635 : block 2635 = true := by decide +kernel
private theorem block_2636 : block 2636 = true := by decide +kernel
private theorem block_2637 : block 2637 = true := by decide +kernel
private theorem block_2638 : block 2638 = true := by decide +kernel
private theorem block_2639 : block 2639 = true := by decide +kernel
private theorem block_2640 : block 2640 = true := by decide +kernel
private theorem block_2641 : block 2641 = true := by decide +kernel
private theorem block_2642 : block 2642 = true := by decide +kernel
private theorem block_2643 : block 2643 = true := by decide +kernel
private theorem block_2644 : block 2644 = true := by decide +kernel
private theorem block_2645 : block 2645 = true := by decide +kernel

theorem checked_S188 (b : ℕ) (hl : 2632 ≤ b) (hh : b < 2646) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2632 ∨ b = 2633 ∨ b = 2634 ∨ b = 2635 ∨ b = 2636 ∨ b = 2637 ∨ b = 2638 ∨ b = 2639 ∨ b = 2640 ∨ b = 2641 ∨ b = 2642 ∨ b = 2643 ∨ b = 2644 ∨ b = 2645 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2632
  · exact block_2633
  · exact block_2634
  · exact block_2635
  · exact block_2636
  · exact block_2637
  · exact block_2638
  · exact block_2639
  · exact block_2640
  · exact block_2641
  · exact block_2642
  · exact block_2643
  · exact block_2644
  · exact block_2645

end BFAsymptotic.ExactNode.CachedNode22
