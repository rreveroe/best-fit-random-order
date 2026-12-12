import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1162 : block 1162 = true := by decide +kernel
private theorem block_1163 : block 1163 = true := by decide +kernel
private theorem block_1164 : block 1164 = true := by decide +kernel
private theorem block_1165 : block 1165 = true := by decide +kernel
private theorem block_1166 : block 1166 = true := by decide +kernel
private theorem block_1167 : block 1167 = true := by decide +kernel
private theorem block_1168 : block 1168 = true := by decide +kernel
private theorem block_1169 : block 1169 = true := by decide +kernel
private theorem block_1170 : block 1170 = true := by decide +kernel
private theorem block_1171 : block 1171 = true := by decide +kernel
private theorem block_1172 : block 1172 = true := by decide +kernel
private theorem block_1173 : block 1173 = true := by decide +kernel
private theorem block_1174 : block 1174 = true := by decide +kernel
private theorem block_1175 : block 1175 = true := by decide +kernel

theorem checked_S083 (b : ℕ) (hl : 1162 ≤ b) (hh : b < 1176) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1162 ∨ b = 1163 ∨ b = 1164 ∨ b = 1165 ∨ b = 1166 ∨ b = 1167 ∨ b = 1168 ∨ b = 1169 ∨ b = 1170 ∨ b = 1171 ∨ b = 1172 ∨ b = 1173 ∨ b = 1174 ∨ b = 1175 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1162
  · exact block_1163
  · exact block_1164
  · exact block_1165
  · exact block_1166
  · exact block_1167
  · exact block_1168
  · exact block_1169
  · exact block_1170
  · exact block_1171
  · exact block_1172
  · exact block_1173
  · exact block_1174
  · exact block_1175

end BFAsymptotic.ExactNode.CachedNode22
