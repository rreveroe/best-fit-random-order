import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1078 : block 1078 = true := by decide +kernel
private theorem block_1079 : block 1079 = true := by decide +kernel
private theorem block_1080 : block 1080 = true := by decide +kernel
private theorem block_1081 : block 1081 = true := by decide +kernel
private theorem block_1082 : block 1082 = true := by decide +kernel
private theorem block_1083 : block 1083 = true := by decide +kernel
private theorem block_1084 : block 1084 = true := by decide +kernel

theorem checked_S154 (b : ℕ) (hl : 1078 ≤ b) (hh : b < 1085) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1078 ∨ b = 1079 ∨ b = 1080 ∨ b = 1081 ∨ b = 1082 ∨ b = 1083 ∨ b = 1084 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1078
  · exact block_1079
  · exact block_1080
  · exact block_1081
  · exact block_1082
  · exact block_1083
  · exact block_1084

end BFAsymptotic.ExactNode.CachedNode15Sorted
