import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_924 : block 924 = true := by decide +kernel
private theorem block_925 : block 925 = true := by decide +kernel
private theorem block_926 : block 926 = true := by decide +kernel
private theorem block_927 : block 927 = true := by decide +kernel
private theorem block_928 : block 928 = true := by decide +kernel
private theorem block_929 : block 929 = true := by decide +kernel
private theorem block_930 : block 930 = true := by decide +kernel

theorem checked_S132 (b : ℕ) (hl : 924 ≤ b) (hh : b < 931) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 924 ∨ b = 925 ∨ b = 926 ∨ b = 927 ∨ b = 928 ∨ b = 929 ∨ b = 930 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_924
  · exact block_925
  · exact block_926
  · exact block_927
  · exact block_928
  · exact block_929
  · exact block_930

end BFAsymptotic.ExactNode.CachedNode15Sorted
