import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2639 : block 2639 = true := by decide +kernel
private theorem block_2640 : block 2640 = true := by decide +kernel
private theorem block_2641 : block 2641 = true := by decide +kernel
private theorem block_2642 : block 2642 = true := by decide +kernel
private theorem block_2643 : block 2643 = true := by decide +kernel
private theorem block_2644 : block 2644 = true := by decide +kernel
private theorem block_2645 : block 2645 = true := by decide +kernel

theorem checked_S377 (b : ℕ) (hl : 2639 ≤ b) (hh : b < 2646) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2639 ∨ b = 2640 ∨ b = 2641 ∨ b = 2642 ∨ b = 2643 ∨ b = 2644 ∨ b = 2645 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2639
  · exact block_2640
  · exact block_2641
  · exact block_2642
  · exact block_2643
  · exact block_2644
  · exact block_2645

end BFAsymptotic.ExactNode.CachedNode15Sorted
