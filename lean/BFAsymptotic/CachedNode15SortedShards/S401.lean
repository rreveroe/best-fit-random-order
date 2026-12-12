import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2807 : block 2807 = true := by decide +kernel
private theorem block_2808 : block 2808 = true := by decide +kernel
private theorem block_2809 : block 2809 = true := by decide +kernel
private theorem block_2810 : block 2810 = true := by decide +kernel
private theorem block_2811 : block 2811 = true := by decide +kernel
private theorem block_2812 : block 2812 = true := by decide +kernel
private theorem block_2813 : block 2813 = true := by decide +kernel

theorem checked_S401 (b : ℕ) (hl : 2807 ≤ b) (hh : b < 2814) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2807 ∨ b = 2808 ∨ b = 2809 ∨ b = 2810 ∨ b = 2811 ∨ b = 2812 ∨ b = 2813 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2807
  · exact block_2808
  · exact block_2809
  · exact block_2810
  · exact block_2811
  · exact block_2812
  · exact block_2813

end BFAsymptotic.ExactNode.CachedNode15Sorted
