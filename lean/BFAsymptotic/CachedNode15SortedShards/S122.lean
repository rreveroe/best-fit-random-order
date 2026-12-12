import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_854 : block 854 = true := by decide +kernel
private theorem block_855 : block 855 = true := by decide +kernel
private theorem block_856 : block 856 = true := by decide +kernel
private theorem block_857 : block 857 = true := by decide +kernel
private theorem block_858 : block 858 = true := by decide +kernel
private theorem block_859 : block 859 = true := by decide +kernel
private theorem block_860 : block 860 = true := by decide +kernel

theorem checked_S122 (b : ℕ) (hl : 854 ≤ b) (hh : b < 861) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 854 ∨ b = 855 ∨ b = 856 ∨ b = 857 ∨ b = 858 ∨ b = 859 ∨ b = 860 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_854
  · exact block_855
  · exact block_856
  · exact block_857
  · exact block_858
  · exact block_859
  · exact block_860

end BFAsymptotic.ExactNode.CachedNode15Sorted
