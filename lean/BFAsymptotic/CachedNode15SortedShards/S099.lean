import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_693 : block 693 = true := by decide +kernel
private theorem block_694 : block 694 = true := by decide +kernel
private theorem block_695 : block 695 = true := by decide +kernel
private theorem block_696 : block 696 = true := by decide +kernel
private theorem block_697 : block 697 = true := by decide +kernel
private theorem block_698 : block 698 = true := by decide +kernel
private theorem block_699 : block 699 = true := by decide +kernel

theorem checked_S099 (b : ℕ) (hl : 693 ≤ b) (hh : b < 700) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 693 ∨ b = 694 ∨ b = 695 ∨ b = 696 ∨ b = 697 ∨ b = 698 ∨ b = 699 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_693
  · exact block_694
  · exact block_695
  · exact block_696
  · exact block_697
  · exact block_698
  · exact block_699

end BFAsymptotic.ExactNode.CachedNode15Sorted
