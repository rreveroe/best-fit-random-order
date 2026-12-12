import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1120 : block 1120 = true := by decide +kernel
private theorem block_1121 : block 1121 = true := by decide +kernel
private theorem block_1122 : block 1122 = true := by decide +kernel
private theorem block_1123 : block 1123 = true := by decide +kernel
private theorem block_1124 : block 1124 = true := by decide +kernel
private theorem block_1125 : block 1125 = true := by decide +kernel
private theorem block_1126 : block 1126 = true := by decide +kernel
private theorem block_1127 : block 1127 = true := by decide +kernel
private theorem block_1128 : block 1128 = true := by decide +kernel
private theorem block_1129 : block 1129 = true := by decide +kernel
private theorem block_1130 : block 1130 = true := by decide +kernel
private theorem block_1131 : block 1131 = true := by decide +kernel
private theorem block_1132 : block 1132 = true := by decide +kernel
private theorem block_1133 : block 1133 = true := by decide +kernel

theorem checked_S080 (b : ℕ) (hl : 1120 ≤ b) (hh : b < 1134) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1120 ∨ b = 1121 ∨ b = 1122 ∨ b = 1123 ∨ b = 1124 ∨ b = 1125 ∨ b = 1126 ∨ b = 1127 ∨ b = 1128 ∨ b = 1129 ∨ b = 1130 ∨ b = 1131 ∨ b = 1132 ∨ b = 1133 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1120
  · exact block_1121
  · exact block_1122
  · exact block_1123
  · exact block_1124
  · exact block_1125
  · exact block_1126
  · exact block_1127
  · exact block_1128
  · exact block_1129
  · exact block_1130
  · exact block_1131
  · exact block_1132
  · exact block_1133

end BFAsymptotic.ExactNode.CachedNode22
