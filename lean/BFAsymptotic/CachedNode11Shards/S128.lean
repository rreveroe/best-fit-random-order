import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1280 : block 1280 = true := by decide +kernel
private theorem block_1281 : block 1281 = true := by decide +kernel
private theorem block_1282 : block 1282 = true := by decide +kernel
private theorem block_1283 : block 1283 = true := by decide +kernel
private theorem block_1284 : block 1284 = true := by decide +kernel
private theorem block_1285 : block 1285 = true := by decide +kernel
private theorem block_1286 : block 1286 = true := by decide +kernel
private theorem block_1287 : block 1287 = true := by decide +kernel
private theorem block_1288 : block 1288 = true := by decide +kernel
private theorem block_1289 : block 1289 = true := by decide +kernel

theorem checked_S128 (b : ℕ) (hl : 1280 ≤ b) (hh : b < 1290) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 1280 ∨ b = 1281 ∨ b = 1282 ∨ b = 1283 ∨ b = 1284 ∨ b = 1285 ∨ b = 1286 ∨ b = 1287 ∨ b = 1288 ∨ b = 1289 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1280
  · exact block_1281
  · exact block_1282
  · exact block_1283
  · exact block_1284
  · exact block_1285
  · exact block_1286
  · exact block_1287
  · exact block_1288
  · exact block_1289

end BFAsymptotic.ExactNode.CachedNode11
