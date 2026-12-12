import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1456 : block 1456 = true := by decide +kernel
private theorem block_1457 : block 1457 = true := by decide +kernel
private theorem block_1458 : block 1458 = true := by decide +kernel
private theorem block_1459 : block 1459 = true := by decide +kernel
private theorem block_1460 : block 1460 = true := by decide +kernel
private theorem block_1461 : block 1461 = true := by decide +kernel
private theorem block_1462 : block 1462 = true := by decide +kernel

theorem checked_S208 (b : ℕ) (hl : 1456 ≤ b) (hh : b < 1463) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1456 ∨ b = 1457 ∨ b = 1458 ∨ b = 1459 ∨ b = 1460 ∨ b = 1461 ∨ b = 1462 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1456
  · exact block_1457
  · exact block_1458
  · exact block_1459
  · exact block_1460
  · exact block_1461
  · exact block_1462

end BFAsymptotic.ExactNode.CachedNode15Sorted
