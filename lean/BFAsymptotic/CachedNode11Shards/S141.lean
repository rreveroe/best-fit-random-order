import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1410 : block 1410 = true := by decide +kernel
private theorem block_1411 : block 1411 = true := by decide +kernel
private theorem block_1412 : block 1412 = true := by decide +kernel
private theorem block_1413 : block 1413 = true := by decide +kernel
private theorem block_1414 : block 1414 = true := by decide +kernel
private theorem block_1415 : block 1415 = true := by decide +kernel
private theorem block_1416 : block 1416 = true := by decide +kernel
private theorem block_1417 : block 1417 = true := by decide +kernel
private theorem block_1418 : block 1418 = true := by decide +kernel
private theorem block_1419 : block 1419 = true := by decide +kernel

theorem checked_S141 (b : ℕ) (hl : 1410 ≤ b) (hh : b < 1420) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 1410 ∨ b = 1411 ∨ b = 1412 ∨ b = 1413 ∨ b = 1414 ∨ b = 1415 ∨ b = 1416 ∨ b = 1417 ∨ b = 1418 ∨ b = 1419 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1410
  · exact block_1411
  · exact block_1412
  · exact block_1413
  · exact block_1414
  · exact block_1415
  · exact block_1416
  · exact block_1417
  · exact block_1418
  · exact block_1419

end BFAsymptotic.ExactNode.CachedNode11
