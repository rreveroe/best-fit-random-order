import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3038 : block 3038 = true := by decide +kernel
private theorem block_3039 : block 3039 = true := by decide +kernel
private theorem block_3040 : block 3040 = true := by decide +kernel
private theorem block_3041 : block 3041 = true := by decide +kernel
private theorem block_3042 : block 3042 = true := by decide +kernel
private theorem block_3043 : block 3043 = true := by decide +kernel
private theorem block_3044 : block 3044 = true := by decide +kernel

theorem checked_S434 (b : ℕ) (hl : 3038 ≤ b) (hh : b < 3045) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3038 ∨ b = 3039 ∨ b = 3040 ∨ b = 3041 ∨ b = 3042 ∨ b = 3043 ∨ b = 3044 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3038
  · exact block_3039
  · exact block_3040
  · exact block_3041
  · exact block_3042
  · exact block_3043
  · exact block_3044

end BFAsymptotic.ExactNode.CachedNode15Sorted
