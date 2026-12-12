import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1090 : block 1090 = true := by decide +kernel
private theorem block_1091 : block 1091 = true := by decide +kernel
private theorem block_1092 : block 1092 = true := by decide +kernel
private theorem block_1093 : block 1093 = true := by decide +kernel
private theorem block_1094 : block 1094 = true := by decide +kernel
private theorem block_1095 : block 1095 = true := by decide +kernel
private theorem block_1096 : block 1096 = true := by decide +kernel
private theorem block_1097 : block 1097 = true := by decide +kernel
private theorem block_1098 : block 1098 = true := by decide +kernel
private theorem block_1099 : block 1099 = true := by decide +kernel

theorem checked_S109 (b : ℕ) (hl : 1090 ≤ b) (hh : b < 1100) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 1090 ∨ b = 1091 ∨ b = 1092 ∨ b = 1093 ∨ b = 1094 ∨ b = 1095 ∨ b = 1096 ∨ b = 1097 ∨ b = 1098 ∨ b = 1099 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1090
  · exact block_1091
  · exact block_1092
  · exact block_1093
  · exact block_1094
  · exact block_1095
  · exact block_1096
  · exact block_1097
  · exact block_1098
  · exact block_1099

end BFAsymptotic.ExactNode.CachedNode12
