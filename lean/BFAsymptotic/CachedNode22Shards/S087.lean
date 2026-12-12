import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1218 : block 1218 = true := by decide +kernel
private theorem block_1219 : block 1219 = true := by decide +kernel
private theorem block_1220 : block 1220 = true := by decide +kernel
private theorem block_1221 : block 1221 = true := by decide +kernel
private theorem block_1222 : block 1222 = true := by decide +kernel
private theorem block_1223 : block 1223 = true := by decide +kernel
private theorem block_1224 : block 1224 = true := by decide +kernel
private theorem block_1225 : block 1225 = true := by decide +kernel
private theorem block_1226 : block 1226 = true := by decide +kernel
private theorem block_1227 : block 1227 = true := by decide +kernel
private theorem block_1228 : block 1228 = true := by decide +kernel
private theorem block_1229 : block 1229 = true := by decide +kernel
private theorem block_1230 : block 1230 = true := by decide +kernel
private theorem block_1231 : block 1231 = true := by decide +kernel

theorem checked_S087 (b : ℕ) (hl : 1218 ≤ b) (hh : b < 1232) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1218 ∨ b = 1219 ∨ b = 1220 ∨ b = 1221 ∨ b = 1222 ∨ b = 1223 ∨ b = 1224 ∨ b = 1225 ∨ b = 1226 ∨ b = 1227 ∨ b = 1228 ∨ b = 1229 ∨ b = 1230 ∨ b = 1231 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1218
  · exact block_1219
  · exact block_1220
  · exact block_1221
  · exact block_1222
  · exact block_1223
  · exact block_1224
  · exact block_1225
  · exact block_1226
  · exact block_1227
  · exact block_1228
  · exact block_1229
  · exact block_1230
  · exact block_1231

end BFAsymptotic.ExactNode.CachedNode22
