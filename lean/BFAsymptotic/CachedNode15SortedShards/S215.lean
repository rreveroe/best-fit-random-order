import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1505 : block 1505 = true := by decide +kernel
private theorem block_1506 : block 1506 = true := by decide +kernel
private theorem block_1507 : block 1507 = true := by decide +kernel
private theorem block_1508 : block 1508 = true := by decide +kernel
private theorem block_1509 : block 1509 = true := by decide +kernel
private theorem block_1510 : block 1510 = true := by decide +kernel
private theorem block_1511 : block 1511 = true := by decide +kernel

theorem checked_S215 (b : ℕ) (hl : 1505 ≤ b) (hh : b < 1512) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1505 ∨ b = 1506 ∨ b = 1507 ∨ b = 1508 ∨ b = 1509 ∨ b = 1510 ∨ b = 1511 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1505
  · exact block_1506
  · exact block_1507
  · exact block_1508
  · exact block_1509
  · exact block_1510
  · exact block_1511

end BFAsymptotic.ExactNode.CachedNode15Sorted
