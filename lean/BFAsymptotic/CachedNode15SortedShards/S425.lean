import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2975 : block 2975 = true := by decide +kernel
private theorem block_2976 : block 2976 = true := by decide +kernel
private theorem block_2977 : block 2977 = true := by decide +kernel
private theorem block_2978 : block 2978 = true := by decide +kernel
private theorem block_2979 : block 2979 = true := by decide +kernel
private theorem block_2980 : block 2980 = true := by decide +kernel
private theorem block_2981 : block 2981 = true := by decide +kernel

theorem checked_S425 (b : ℕ) (hl : 2975 ≤ b) (hh : b < 2982) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2975 ∨ b = 2976 ∨ b = 2977 ∨ b = 2978 ∨ b = 2979 ∨ b = 2980 ∨ b = 2981 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2975
  · exact block_2976
  · exact block_2977
  · exact block_2978
  · exact block_2979
  · exact block_2980
  · exact block_2981

end BFAsymptotic.ExactNode.CachedNode15Sorted
