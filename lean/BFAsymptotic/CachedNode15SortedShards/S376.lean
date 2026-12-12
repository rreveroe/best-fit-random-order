import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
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

theorem checked_S376 (b : ℕ) (hl : 2632 ≤ b) (hh : b < 2639) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2632 ∨ b = 2633 ∨ b = 2634 ∨ b = 2635 ∨ b = 2636 ∨ b = 2637 ∨ b = 2638 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2632
  · exact block_2633
  · exact block_2634
  · exact block_2635
  · exact block_2636
  · exact block_2637
  · exact block_2638

end BFAsymptotic.ExactNode.CachedNode15Sorted
