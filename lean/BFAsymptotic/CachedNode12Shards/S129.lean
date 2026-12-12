import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1290 : block 1290 = true := by decide +kernel
private theorem block_1291 : block 1291 = true := by decide +kernel
private theorem block_1292 : block 1292 = true := by decide +kernel
private theorem block_1293 : block 1293 = true := by decide +kernel
private theorem block_1294 : block 1294 = true := by decide +kernel
private theorem block_1295 : block 1295 = true := by decide +kernel
private theorem block_1296 : block 1296 = true := by decide +kernel
private theorem block_1297 : block 1297 = true := by decide +kernel
private theorem block_1298 : block 1298 = true := by decide +kernel
private theorem block_1299 : block 1299 = true := by decide +kernel

theorem checked_S129 (b : ℕ) (hl : 1290 ≤ b) (hh : b < 1300) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 1290 ∨ b = 1291 ∨ b = 1292 ∨ b = 1293 ∨ b = 1294 ∨ b = 1295 ∨ b = 1296 ∨ b = 1297 ∨ b = 1298 ∨ b = 1299 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1290
  · exact block_1291
  · exact block_1292
  · exact block_1293
  · exact block_1294
  · exact block_1295
  · exact block_1296
  · exact block_1297
  · exact block_1298
  · exact block_1299

end BFAsymptotic.ExactNode.CachedNode12
