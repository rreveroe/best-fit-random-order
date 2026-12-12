import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1372 : block 1372 = true := by decide +kernel
private theorem block_1373 : block 1373 = true := by decide +kernel
private theorem block_1374 : block 1374 = true := by decide +kernel
private theorem block_1375 : block 1375 = true := by decide +kernel
private theorem block_1376 : block 1376 = true := by decide +kernel
private theorem block_1377 : block 1377 = true := by decide +kernel
private theorem block_1378 : block 1378 = true := by decide +kernel
private theorem block_1379 : block 1379 = true := by decide +kernel
private theorem block_1380 : block 1380 = true := by decide +kernel
private theorem block_1381 : block 1381 = true := by decide +kernel
private theorem block_1382 : block 1382 = true := by decide +kernel
private theorem block_1383 : block 1383 = true := by decide +kernel
private theorem block_1384 : block 1384 = true := by decide +kernel
private theorem block_1385 : block 1385 = true := by decide +kernel

theorem checked_S098 (b : ℕ) (hl : 1372 ≤ b) (hh : b < 1386) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1372 ∨ b = 1373 ∨ b = 1374 ∨ b = 1375 ∨ b = 1376 ∨ b = 1377 ∨ b = 1378 ∨ b = 1379 ∨ b = 1380 ∨ b = 1381 ∨ b = 1382 ∨ b = 1383 ∨ b = 1384 ∨ b = 1385 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1372
  · exact block_1373
  · exact block_1374
  · exact block_1375
  · exact block_1376
  · exact block_1377
  · exact block_1378
  · exact block_1379
  · exact block_1380
  · exact block_1381
  · exact block_1382
  · exact block_1383
  · exact block_1384
  · exact block_1385

end BFAsymptotic.ExactNode.CachedNode22
