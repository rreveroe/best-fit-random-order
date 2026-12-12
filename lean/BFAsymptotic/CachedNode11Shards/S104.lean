import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1040 : block 1040 = true := by decide +kernel
private theorem block_1041 : block 1041 = true := by decide +kernel
private theorem block_1042 : block 1042 = true := by decide +kernel
private theorem block_1043 : block 1043 = true := by decide +kernel
private theorem block_1044 : block 1044 = true := by decide +kernel
private theorem block_1045 : block 1045 = true := by decide +kernel
private theorem block_1046 : block 1046 = true := by decide +kernel
private theorem block_1047 : block 1047 = true := by decide +kernel
private theorem block_1048 : block 1048 = true := by decide +kernel
private theorem block_1049 : block 1049 = true := by decide +kernel

theorem checked_S104 (b : ℕ) (hl : 1040 ≤ b) (hh : b < 1050) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 1040 ∨ b = 1041 ∨ b = 1042 ∨ b = 1043 ∨ b = 1044 ∨ b = 1045 ∨ b = 1046 ∨ b = 1047 ∨ b = 1048 ∨ b = 1049 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1040
  · exact block_1041
  · exact block_1042
  · exact block_1043
  · exact block_1044
  · exact block_1045
  · exact block_1046
  · exact block_1047
  · exact block_1048
  · exact block_1049

end BFAsymptotic.ExactNode.CachedNode11
