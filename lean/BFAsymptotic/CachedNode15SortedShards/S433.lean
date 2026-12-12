import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3031 : block 3031 = true := by decide +kernel
private theorem block_3032 : block 3032 = true := by decide +kernel
private theorem block_3033 : block 3033 = true := by decide +kernel
private theorem block_3034 : block 3034 = true := by decide +kernel
private theorem block_3035 : block 3035 = true := by decide +kernel
private theorem block_3036 : block 3036 = true := by decide +kernel
private theorem block_3037 : block 3037 = true := by decide +kernel

theorem checked_S433 (b : ℕ) (hl : 3031 ≤ b) (hh : b < 3038) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3031 ∨ b = 3032 ∨ b = 3033 ∨ b = 3034 ∨ b = 3035 ∨ b = 3036 ∨ b = 3037 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3031
  · exact block_3032
  · exact block_3033
  · exact block_3034
  · exact block_3035
  · exact block_3036
  · exact block_3037

end BFAsymptotic.ExactNode.CachedNode15Sorted
