import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1400 : block 1400 = true := by decide +kernel
private theorem block_1401 : block 1401 = true := by decide +kernel
private theorem block_1402 : block 1402 = true := by decide +kernel
private theorem block_1403 : block 1403 = true := by decide +kernel
private theorem block_1404 : block 1404 = true := by decide +kernel
private theorem block_1405 : block 1405 = true := by decide +kernel
private theorem block_1406 : block 1406 = true := by decide +kernel
private theorem block_1407 : block 1407 = true := by decide +kernel
private theorem block_1408 : block 1408 = true := by decide +kernel
private theorem block_1409 : block 1409 = true := by decide +kernel
private theorem block_1410 : block 1410 = true := by decide +kernel
private theorem block_1411 : block 1411 = true := by decide +kernel
private theorem block_1412 : block 1412 = true := by decide +kernel
private theorem block_1413 : block 1413 = true := by decide +kernel

theorem checked_S100 (b : ℕ) (hl : 1400 ≤ b) (hh : b < 1414) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1400 ∨ b = 1401 ∨ b = 1402 ∨ b = 1403 ∨ b = 1404 ∨ b = 1405 ∨ b = 1406 ∨ b = 1407 ∨ b = 1408 ∨ b = 1409 ∨ b = 1410 ∨ b = 1411 ∨ b = 1412 ∨ b = 1413 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1400
  · exact block_1401
  · exact block_1402
  · exact block_1403
  · exact block_1404
  · exact block_1405
  · exact block_1406
  · exact block_1407
  · exact block_1408
  · exact block_1409
  · exact block_1410
  · exact block_1411
  · exact block_1412
  · exact block_1413

end BFAsymptotic.ExactNode.CachedNode22
