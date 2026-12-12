import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2800 : block 2800 = true := by decide +kernel
private theorem block_2801 : block 2801 = true := by decide +kernel
private theorem block_2802 : block 2802 = true := by decide +kernel
private theorem block_2803 : block 2803 = true := by decide +kernel
private theorem block_2804 : block 2804 = true := by decide +kernel
private theorem block_2805 : block 2805 = true := by decide +kernel
private theorem block_2806 : block 2806 = true := by decide +kernel

theorem checked_S400 (b : ℕ) (hl : 2800 ≤ b) (hh : b < 2807) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2800 ∨ b = 2801 ∨ b = 2802 ∨ b = 2803 ∨ b = 2804 ∨ b = 2805 ∨ b = 2806 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2800
  · exact block_2801
  · exact block_2802
  · exact block_2803
  · exact block_2804
  · exact block_2805
  · exact block_2806

end BFAsymptotic.ExactNode.CachedNode15Sorted
