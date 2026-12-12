import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1274 : block 1274 = true := by decide +kernel
private theorem block_1275 : block 1275 = true := by decide +kernel
private theorem block_1276 : block 1276 = true := by decide +kernel
private theorem block_1277 : block 1277 = true := by decide +kernel
private theorem block_1278 : block 1278 = true := by decide +kernel
private theorem block_1279 : block 1279 = true := by decide +kernel
private theorem block_1280 : block 1280 = true := by decide +kernel
private theorem block_1281 : block 1281 = true := by decide +kernel
private theorem block_1282 : block 1282 = true := by decide +kernel
private theorem block_1283 : block 1283 = true := by decide +kernel
private theorem block_1284 : block 1284 = true := by decide +kernel
private theorem block_1285 : block 1285 = true := by decide +kernel
private theorem block_1286 : block 1286 = true := by decide +kernel
private theorem block_1287 : block 1287 = true := by decide +kernel

theorem checked_S091 (b : ℕ) (hl : 1274 ≤ b) (hh : b < 1288) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1274 ∨ b = 1275 ∨ b = 1276 ∨ b = 1277 ∨ b = 1278 ∨ b = 1279 ∨ b = 1280 ∨ b = 1281 ∨ b = 1282 ∨ b = 1283 ∨ b = 1284 ∨ b = 1285 ∨ b = 1286 ∨ b = 1287 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1274
  · exact block_1275
  · exact block_1276
  · exact block_1277
  · exact block_1278
  · exact block_1279
  · exact block_1280
  · exact block_1281
  · exact block_1282
  · exact block_1283
  · exact block_1284
  · exact block_1285
  · exact block_1286
  · exact block_1287

end BFAsymptotic.ExactNode.CachedNode22
