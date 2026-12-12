import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1390 : block 1390 = true := by decide +kernel
private theorem block_1391 : block 1391 = true := by decide +kernel
private theorem block_1392 : block 1392 = true := by decide +kernel
private theorem block_1393 : block 1393 = true := by decide +kernel
private theorem block_1394 : block 1394 = true := by decide +kernel
private theorem block_1395 : block 1395 = true := by decide +kernel
private theorem block_1396 : block 1396 = true := by decide +kernel
private theorem block_1397 : block 1397 = true := by decide +kernel
private theorem block_1398 : block 1398 = true := by decide +kernel
private theorem block_1399 : block 1399 = true := by decide +kernel

theorem checked_S139 (b : ℕ) (hl : 1390 ≤ b) (hh : b < 1400) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 1390 ∨ b = 1391 ∨ b = 1392 ∨ b = 1393 ∨ b = 1394 ∨ b = 1395 ∨ b = 1396 ∨ b = 1397 ∨ b = 1398 ∨ b = 1399 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1390
  · exact block_1391
  · exact block_1392
  · exact block_1393
  · exact block_1394
  · exact block_1395
  · exact block_1396
  · exact block_1397
  · exact block_1398
  · exact block_1399

end BFAsymptotic.ExactNode.CachedNode11
