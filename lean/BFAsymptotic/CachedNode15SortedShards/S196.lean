import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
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

theorem checked_S196 (b : ℕ) (hl : 1372 ≤ b) (hh : b < 1379) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1372 ∨ b = 1373 ∨ b = 1374 ∨ b = 1375 ∨ b = 1376 ∨ b = 1377 ∨ b = 1378 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1372
  · exact block_1373
  · exact block_1374
  · exact block_1375
  · exact block_1376
  · exact block_1377
  · exact block_1378

end BFAsymptotic.ExactNode.CachedNode15Sorted
