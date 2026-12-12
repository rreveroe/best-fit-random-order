import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1380 : block 1380 = true := by decide +kernel
private theorem block_1381 : block 1381 = true := by decide +kernel
private theorem block_1382 : block 1382 = true := by decide +kernel
private theorem block_1383 : block 1383 = true := by decide +kernel
private theorem block_1384 : block 1384 = true := by decide +kernel
private theorem block_1385 : block 1385 = true := by decide +kernel
private theorem block_1386 : block 1386 = true := by decide +kernel
private theorem block_1387 : block 1387 = true := by decide +kernel
private theorem block_1388 : block 1388 = true := by decide +kernel
private theorem block_1389 : block 1389 = true := by decide +kernel

theorem checked_S138 (b : ℕ) (hl : 1380 ≤ b) (hh : b < 1390) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 1380 ∨ b = 1381 ∨ b = 1382 ∨ b = 1383 ∨ b = 1384 ∨ b = 1385 ∨ b = 1386 ∨ b = 1387 ∨ b = 1388 ∨ b = 1389 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1380
  · exact block_1381
  · exact block_1382
  · exact block_1383
  · exact block_1384
  · exact block_1385
  · exact block_1386
  · exact block_1387
  · exact block_1388
  · exact block_1389

end BFAsymptotic.ExactNode.CachedNode11
