import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1386 : block 1386 = true := by decide +kernel
private theorem block_1387 : block 1387 = true := by decide +kernel
private theorem block_1388 : block 1388 = true := by decide +kernel
private theorem block_1389 : block 1389 = true := by decide +kernel
private theorem block_1390 : block 1390 = true := by decide +kernel
private theorem block_1391 : block 1391 = true := by decide +kernel
private theorem block_1392 : block 1392 = true := by decide +kernel

theorem checked_S198 (b : ℕ) (hl : 1386 ≤ b) (hh : b < 1393) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1386 ∨ b = 1387 ∨ b = 1388 ∨ b = 1389 ∨ b = 1390 ∨ b = 1391 ∨ b = 1392 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1386
  · exact block_1387
  · exact block_1388
  · exact block_1389
  · exact block_1390
  · exact block_1391
  · exact block_1392

end BFAsymptotic.ExactNode.CachedNode15Sorted
