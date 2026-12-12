import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1246 : block 1246 = true := by decide +kernel
private theorem block_1247 : block 1247 = true := by decide +kernel
private theorem block_1248 : block 1248 = true := by decide +kernel
private theorem block_1249 : block 1249 = true := by decide +kernel
private theorem block_1250 : block 1250 = true := by decide +kernel
private theorem block_1251 : block 1251 = true := by decide +kernel
private theorem block_1252 : block 1252 = true := by decide +kernel
private theorem block_1253 : block 1253 = true := by decide +kernel
private theorem block_1254 : block 1254 = true := by decide +kernel
private theorem block_1255 : block 1255 = true := by decide +kernel
private theorem block_1256 : block 1256 = true := by decide +kernel
private theorem block_1257 : block 1257 = true := by decide +kernel
private theorem block_1258 : block 1258 = true := by decide +kernel
private theorem block_1259 : block 1259 = true := by decide +kernel

theorem checked_S089 (b : ℕ) (hl : 1246 ≤ b) (hh : b < 1260) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1246 ∨ b = 1247 ∨ b = 1248 ∨ b = 1249 ∨ b = 1250 ∨ b = 1251 ∨ b = 1252 ∨ b = 1253 ∨ b = 1254 ∨ b = 1255 ∨ b = 1256 ∨ b = 1257 ∨ b = 1258 ∨ b = 1259 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1246
  · exact block_1247
  · exact block_1248
  · exact block_1249
  · exact block_1250
  · exact block_1251
  · exact block_1252
  · exact block_1253
  · exact block_1254
  · exact block_1255
  · exact block_1256
  · exact block_1257
  · exact block_1258
  · exact block_1259

end BFAsymptotic.ExactNode.CachedNode22
