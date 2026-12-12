import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1344 : block 1344 = true := by decide +kernel
private theorem block_1345 : block 1345 = true := by decide +kernel
private theorem block_1346 : block 1346 = true := by decide +kernel
private theorem block_1347 : block 1347 = true := by decide +kernel
private theorem block_1348 : block 1348 = true := by decide +kernel
private theorem block_1349 : block 1349 = true := by decide +kernel
private theorem block_1350 : block 1350 = true := by decide +kernel

theorem checked_S192 (b : ℕ) (hl : 1344 ≤ b) (hh : b < 1351) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1344 ∨ b = 1345 ∨ b = 1346 ∨ b = 1347 ∨ b = 1348 ∨ b = 1349 ∨ b = 1350 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1344
  · exact block_1345
  · exact block_1346
  · exact block_1347
  · exact block_1348
  · exact block_1349
  · exact block_1350

end BFAsymptotic.ExactNode.CachedNode15Sorted
