import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1092 : block 1092 = true := by decide +kernel
private theorem block_1093 : block 1093 = true := by decide +kernel
private theorem block_1094 : block 1094 = true := by decide +kernel
private theorem block_1095 : block 1095 = true := by decide +kernel
private theorem block_1096 : block 1096 = true := by decide +kernel
private theorem block_1097 : block 1097 = true := by decide +kernel
private theorem block_1098 : block 1098 = true := by decide +kernel
private theorem block_1099 : block 1099 = true := by decide +kernel
private theorem block_1100 : block 1100 = true := by decide +kernel
private theorem block_1101 : block 1101 = true := by decide +kernel
private theorem block_1102 : block 1102 = true := by decide +kernel
private theorem block_1103 : block 1103 = true := by decide +kernel
private theorem block_1104 : block 1104 = true := by decide +kernel
private theorem block_1105 : block 1105 = true := by decide +kernel

theorem checked_S078 (b : ℕ) (hl : 1092 ≤ b) (hh : b < 1106) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1092 ∨ b = 1093 ∨ b = 1094 ∨ b = 1095 ∨ b = 1096 ∨ b = 1097 ∨ b = 1098 ∨ b = 1099 ∨ b = 1100 ∨ b = 1101 ∨ b = 1102 ∨ b = 1103 ∨ b = 1104 ∨ b = 1105 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1092
  · exact block_1093
  · exact block_1094
  · exact block_1095
  · exact block_1096
  · exact block_1097
  · exact block_1098
  · exact block_1099
  · exact block_1100
  · exact block_1101
  · exact block_1102
  · exact block_1103
  · exact block_1104
  · exact block_1105

end BFAsymptotic.ExactNode.CachedNode22
