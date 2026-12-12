import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1278 : block 1278 = true := by decide +kernel
private theorem block_1279 : block 1279 = true := by decide +kernel
private theorem block_1280 : block 1280 = true := by decide +kernel
private theorem block_1281 : block 1281 = true := by decide +kernel
private theorem block_1282 : block 1282 = true := by decide +kernel
private theorem block_1283 : block 1283 = true := by decide +kernel
private theorem block_1284 : block 1284 = true := by decide +kernel
private theorem block_1285 : block 1285 = true := by decide +kernel
private theorem block_1286 : block 1286 = true := by decide +kernel

theorem checked_S142 (b : ℕ) (hl : 1278 ≤ b) (hh : b < 1287) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1278 ∨ b = 1279 ∨ b = 1280 ∨ b = 1281 ∨ b = 1282 ∨ b = 1283 ∨ b = 1284 ∨ b = 1285 ∨ b = 1286 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1278
  · exact block_1279
  · exact block_1280
  · exact block_1281
  · exact block_1282
  · exact block_1283
  · exact block_1284
  · exact block_1285
  · exact block_1286

end BFAsymptotic.ExactNode.CachedNode16
