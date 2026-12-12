import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1036 : block 1036 = true := by decide +kernel
private theorem block_1037 : block 1037 = true := by decide +kernel
private theorem block_1038 : block 1038 = true := by decide +kernel
private theorem block_1039 : block 1039 = true := by decide +kernel
private theorem block_1040 : block 1040 = true := by decide +kernel
private theorem block_1041 : block 1041 = true := by decide +kernel
private theorem block_1042 : block 1042 = true := by decide +kernel

theorem checked_S148 (b : ℕ) (hl : 1036 ≤ b) (hh : b < 1043) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1036 ∨ b = 1037 ∨ b = 1038 ∨ b = 1039 ∨ b = 1040 ∨ b = 1041 ∨ b = 1042 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1036
  · exact block_1037
  · exact block_1038
  · exact block_1039
  · exact block_1040
  · exact block_1041
  · exact block_1042

end BFAsymptotic.ExactNode.CachedNode15Sorted
