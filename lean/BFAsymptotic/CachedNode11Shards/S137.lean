import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1370 : block 1370 = true := by decide +kernel
private theorem block_1371 : block 1371 = true := by decide +kernel
private theorem block_1372 : block 1372 = true := by decide +kernel
private theorem block_1373 : block 1373 = true := by decide +kernel
private theorem block_1374 : block 1374 = true := by decide +kernel
private theorem block_1375 : block 1375 = true := by decide +kernel
private theorem block_1376 : block 1376 = true := by decide +kernel
private theorem block_1377 : block 1377 = true := by decide +kernel
private theorem block_1378 : block 1378 = true := by decide +kernel
private theorem block_1379 : block 1379 = true := by decide +kernel

theorem checked_S137 (b : ℕ) (hl : 1370 ≤ b) (hh : b < 1380) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 1370 ∨ b = 1371 ∨ b = 1372 ∨ b = 1373 ∨ b = 1374 ∨ b = 1375 ∨ b = 1376 ∨ b = 1377 ∨ b = 1378 ∨ b = 1379 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1370
  · exact block_1371
  · exact block_1372
  · exact block_1373
  · exact block_1374
  · exact block_1375
  · exact block_1376
  · exact block_1377
  · exact block_1378
  · exact block_1379

end BFAsymptotic.ExactNode.CachedNode11
