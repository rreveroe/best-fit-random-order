import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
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

theorem checked_S140 (b : ℕ) (hl : 1400 ≤ b) (hh : b < 1410) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 1400 ∨ b = 1401 ∨ b = 1402 ∨ b = 1403 ∨ b = 1404 ∨ b = 1405 ∨ b = 1406 ∨ b = 1407 ∨ b = 1408 ∨ b = 1409 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end BFAsymptotic.ExactNode.CachedNode12
