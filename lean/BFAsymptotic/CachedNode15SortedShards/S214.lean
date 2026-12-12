import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1498 : block 1498 = true := by decide +kernel
private theorem block_1499 : block 1499 = true := by decide +kernel
private theorem block_1500 : block 1500 = true := by decide +kernel
private theorem block_1501 : block 1501 = true := by decide +kernel
private theorem block_1502 : block 1502 = true := by decide +kernel
private theorem block_1503 : block 1503 = true := by decide +kernel
private theorem block_1504 : block 1504 = true := by decide +kernel

theorem checked_S214 (b : ℕ) (hl : 1498 ≤ b) (hh : b < 1505) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1498 ∨ b = 1499 ∨ b = 1500 ∨ b = 1501 ∨ b = 1502 ∨ b = 1503 ∨ b = 1504 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1498
  · exact block_1499
  · exact block_1500
  · exact block_1501
  · exact block_1502
  · exact block_1503
  · exact block_1504

end BFAsymptotic.ExactNode.CachedNode15Sorted
