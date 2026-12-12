import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1377 : block 1377 = true := by decide +kernel
private theorem block_1378 : block 1378 = true := by decide +kernel
private theorem block_1379 : block 1379 = true := by decide +kernel
private theorem block_1380 : block 1380 = true := by decide +kernel
private theorem block_1381 : block 1381 = true := by decide +kernel
private theorem block_1382 : block 1382 = true := by decide +kernel
private theorem block_1383 : block 1383 = true := by decide +kernel
private theorem block_1384 : block 1384 = true := by decide +kernel
private theorem block_1385 : block 1385 = true := by decide +kernel

theorem checked_S153 (b : ℕ) (hl : 1377 ≤ b) (hh : b < 1386) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1377 ∨ b = 1378 ∨ b = 1379 ∨ b = 1380 ∨ b = 1381 ∨ b = 1382 ∨ b = 1383 ∨ b = 1384 ∨ b = 1385 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1377
  · exact block_1378
  · exact block_1379
  · exact block_1380
  · exact block_1381
  · exact block_1382
  · exact block_1383
  · exact block_1384
  · exact block_1385

end BFAsymptotic.ExactNode.CachedNode16
