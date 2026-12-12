import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2926 : block 2926 = true := by decide +kernel
private theorem block_2927 : block 2927 = true := by decide +kernel
private theorem block_2928 : block 2928 = true := by decide +kernel
private theorem block_2929 : block 2929 = true := by decide +kernel
private theorem block_2930 : block 2930 = true := by decide +kernel
private theorem block_2931 : block 2931 = true := by decide +kernel
private theorem block_2932 : block 2932 = true := by decide +kernel

theorem checked_S418 (b : ℕ) (hl : 2926 ≤ b) (hh : b < 2933) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2926 ∨ b = 2927 ∨ b = 2928 ∨ b = 2929 ∨ b = 2930 ∨ b = 2931 ∨ b = 2932 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2926
  · exact block_2927
  · exact block_2928
  · exact block_2929
  · exact block_2930
  · exact block_2931
  · exact block_2932

end BFAsymptotic.ExactNode.CachedNode15Sorted
