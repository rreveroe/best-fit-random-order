import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1176 : block 1176 = true := by decide +kernel
private theorem block_1177 : block 1177 = true := by decide +kernel
private theorem block_1178 : block 1178 = true := by decide +kernel
private theorem block_1179 : block 1179 = true := by decide +kernel
private theorem block_1180 : block 1180 = true := by decide +kernel
private theorem block_1181 : block 1181 = true := by decide +kernel
private theorem block_1182 : block 1182 = true := by decide +kernel
private theorem block_1183 : block 1183 = true := by decide +kernel
private theorem block_1184 : block 1184 = true := by decide +kernel
private theorem block_1185 : block 1185 = true := by decide +kernel
private theorem block_1186 : block 1186 = true := by decide +kernel
private theorem block_1187 : block 1187 = true := by decide +kernel
private theorem block_1188 : block 1188 = true := by decide +kernel
private theorem block_1189 : block 1189 = true := by decide +kernel

theorem checked_S084 (b : ℕ) (hl : 1176 ≤ b) (hh : b < 1190) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1176 ∨ b = 1177 ∨ b = 1178 ∨ b = 1179 ∨ b = 1180 ∨ b = 1181 ∨ b = 1182 ∨ b = 1183 ∨ b = 1184 ∨ b = 1185 ∨ b = 1186 ∨ b = 1187 ∨ b = 1188 ∨ b = 1189 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1176
  · exact block_1177
  · exact block_1178
  · exact block_1179
  · exact block_1180
  · exact block_1181
  · exact block_1182
  · exact block_1183
  · exact block_1184
  · exact block_1185
  · exact block_1186
  · exact block_1187
  · exact block_1188
  · exact block_1189

end BFAsymptotic.ExactNode.CachedNode22
