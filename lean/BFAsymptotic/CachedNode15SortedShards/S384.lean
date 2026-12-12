import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2688 : block 2688 = true := by decide +kernel
private theorem block_2689 : block 2689 = true := by decide +kernel
private theorem block_2690 : block 2690 = true := by decide +kernel
private theorem block_2691 : block 2691 = true := by decide +kernel
private theorem block_2692 : block 2692 = true := by decide +kernel
private theorem block_2693 : block 2693 = true := by decide +kernel
private theorem block_2694 : block 2694 = true := by decide +kernel

theorem checked_S384 (b : ℕ) (hl : 2688 ≤ b) (hh : b < 2695) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2688 ∨ b = 2689 ∨ b = 2690 ∨ b = 2691 ∨ b = 2692 ∨ b = 2693 ∨ b = 2694 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2688
  · exact block_2689
  · exact block_2690
  · exact block_2691
  · exact block_2692
  · exact block_2693
  · exact block_2694

end BFAsymptotic.ExactNode.CachedNode15Sorted
