import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2842 : block 2842 = true := by decide +kernel
private theorem block_2843 : block 2843 = true := by decide +kernel
private theorem block_2844 : block 2844 = true := by decide +kernel
private theorem block_2845 : block 2845 = true := by decide +kernel
private theorem block_2846 : block 2846 = true := by decide +kernel
private theorem block_2847 : block 2847 = true := by decide +kernel
private theorem block_2848 : block 2848 = true := by decide +kernel

theorem checked_S406 (b : ℕ) (hl : 2842 ≤ b) (hh : b < 2849) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2842 ∨ b = 2843 ∨ b = 2844 ∨ b = 2845 ∨ b = 2846 ∨ b = 2847 ∨ b = 2848 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2842
  · exact block_2843
  · exact block_2844
  · exact block_2845
  · exact block_2846
  · exact block_2847
  · exact block_2848

end BFAsymptotic.ExactNode.CachedNode15Sorted
