import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1395 : block 1395 = true := by decide +kernel
private theorem block_1396 : block 1396 = true := by decide +kernel
private theorem block_1397 : block 1397 = true := by decide +kernel
private theorem block_1398 : block 1398 = true := by decide +kernel
private theorem block_1399 : block 1399 = true := by decide +kernel
private theorem block_1400 : block 1400 = true := by decide +kernel
private theorem block_1401 : block 1401 = true := by decide +kernel
private theorem block_1402 : block 1402 = true := by decide +kernel
private theorem block_1403 : block 1403 = true := by decide +kernel

theorem checked_S155 (b : ℕ) (hl : 1395 ≤ b) (hh : b < 1404) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1395 ∨ b = 1396 ∨ b = 1397 ∨ b = 1398 ∨ b = 1399 ∨ b = 1400 ∨ b = 1401 ∨ b = 1402 ∨ b = 1403 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1395
  · exact block_1396
  · exact block_1397
  · exact block_1398
  · exact block_1399
  · exact block_1400
  · exact block_1401
  · exact block_1402
  · exact block_1403

end BFAsymptotic.ExactNode.CachedNode16
