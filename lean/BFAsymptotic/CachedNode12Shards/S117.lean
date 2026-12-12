import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1170 : block 1170 = true := by decide +kernel
private theorem block_1171 : block 1171 = true := by decide +kernel
private theorem block_1172 : block 1172 = true := by decide +kernel
private theorem block_1173 : block 1173 = true := by decide +kernel
private theorem block_1174 : block 1174 = true := by decide +kernel
private theorem block_1175 : block 1175 = true := by decide +kernel
private theorem block_1176 : block 1176 = true := by decide +kernel
private theorem block_1177 : block 1177 = true := by decide +kernel
private theorem block_1178 : block 1178 = true := by decide +kernel
private theorem block_1179 : block 1179 = true := by decide +kernel

theorem checked_S117 (b : ℕ) (hl : 1170 ≤ b) (hh : b < 1180) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 1170 ∨ b = 1171 ∨ b = 1172 ∨ b = 1173 ∨ b = 1174 ∨ b = 1175 ∨ b = 1176 ∨ b = 1177 ∨ b = 1178 ∨ b = 1179 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1170
  · exact block_1171
  · exact block_1172
  · exact block_1173
  · exact block_1174
  · exact block_1175
  · exact block_1176
  · exact block_1177
  · exact block_1178
  · exact block_1179

end BFAsymptotic.ExactNode.CachedNode12
