import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2660 : block 2660 = true := by decide +kernel
private theorem block_2661 : block 2661 = true := by decide +kernel
private theorem block_2662 : block 2662 = true := by decide +kernel
private theorem block_2663 : block 2663 = true := by decide +kernel
private theorem block_2664 : block 2664 = true := by decide +kernel
private theorem block_2665 : block 2665 = true := by decide +kernel
private theorem block_2666 : block 2666 = true := by decide +kernel

theorem checked_S380 (b : ℕ) (hl : 2660 ≤ b) (hh : b < 2667) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2660 ∨ b = 2661 ∨ b = 2662 ∨ b = 2663 ∨ b = 2664 ∨ b = 2665 ∨ b = 2666 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2660
  · exact block_2661
  · exact block_2662
  · exact block_2663
  · exact block_2664
  · exact block_2665
  · exact block_2666

end BFAsymptotic.ExactNode.CachedNode15Sorted
