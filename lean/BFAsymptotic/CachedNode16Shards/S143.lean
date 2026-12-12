import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1287 : block 1287 = true := by decide +kernel
private theorem block_1288 : block 1288 = true := by decide +kernel
private theorem block_1289 : block 1289 = true := by decide +kernel
private theorem block_1290 : block 1290 = true := by decide +kernel
private theorem block_1291 : block 1291 = true := by decide +kernel
private theorem block_1292 : block 1292 = true := by decide +kernel
private theorem block_1293 : block 1293 = true := by decide +kernel
private theorem block_1294 : block 1294 = true := by decide +kernel
private theorem block_1295 : block 1295 = true := by decide +kernel

theorem checked_S143 (b : ℕ) (hl : 1287 ≤ b) (hh : b < 1296) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1287 ∨ b = 1288 ∨ b = 1289 ∨ b = 1290 ∨ b = 1291 ∨ b = 1292 ∨ b = 1293 ∨ b = 1294 ∨ b = 1295 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1287
  · exact block_1288
  · exact block_1289
  · exact block_1290
  · exact block_1291
  · exact block_1292
  · exact block_1293
  · exact block_1294
  · exact block_1295

end BFAsymptotic.ExactNode.CachedNode16
