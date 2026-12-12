import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2912 : block 2912 = true := by decide +kernel
private theorem block_2913 : block 2913 = true := by decide +kernel
private theorem block_2914 : block 2914 = true := by decide +kernel
private theorem block_2915 : block 2915 = true := by decide +kernel
private theorem block_2916 : block 2916 = true := by decide +kernel
private theorem block_2917 : block 2917 = true := by decide +kernel
private theorem block_2918 : block 2918 = true := by decide +kernel

theorem checked_S416 (b : ℕ) (hl : 2912 ≤ b) (hh : b < 2919) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2912 ∨ b = 2913 ∨ b = 2914 ∨ b = 2915 ∨ b = 2916 ∨ b = 2917 ∨ b = 2918 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2912
  · exact block_2913
  · exact block_2914
  · exact block_2915
  · exact block_2916
  · exact block_2917
  · exact block_2918

end BFAsymptotic.ExactNode.CachedNode15Sorted
