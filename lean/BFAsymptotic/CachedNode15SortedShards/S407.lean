import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2849 : block 2849 = true := by decide +kernel
private theorem block_2850 : block 2850 = true := by decide +kernel
private theorem block_2851 : block 2851 = true := by decide +kernel
private theorem block_2852 : block 2852 = true := by decide +kernel
private theorem block_2853 : block 2853 = true := by decide +kernel
private theorem block_2854 : block 2854 = true := by decide +kernel
private theorem block_2855 : block 2855 = true := by decide +kernel

theorem checked_S407 (b : ℕ) (hl : 2849 ≤ b) (hh : b < 2856) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2849 ∨ b = 2850 ∨ b = 2851 ∨ b = 2852 ∨ b = 2853 ∨ b = 2854 ∨ b = 2855 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2849
  · exact block_2850
  · exact block_2851
  · exact block_2852
  · exact block_2853
  · exact block_2854
  · exact block_2855

end BFAsymptotic.ExactNode.CachedNode15Sorted
