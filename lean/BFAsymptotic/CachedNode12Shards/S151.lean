import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1510 : block 1510 = true := by decide +kernel
private theorem block_1511 : block 1511 = true := by decide +kernel
private theorem block_1512 : block 1512 = true := by decide +kernel
private theorem block_1513 : block 1513 = true := by decide +kernel
private theorem block_1514 : block 1514 = true := by decide +kernel
private theorem block_1515 : block 1515 = true := by decide +kernel
private theorem block_1516 : block 1516 = true := by decide +kernel
private theorem block_1517 : block 1517 = true := by decide +kernel
private theorem block_1518 : block 1518 = true := by decide +kernel
private theorem block_1519 : block 1519 = true := by decide +kernel

theorem checked_S151 (b : ℕ) (hl : 1510 ≤ b) (hh : b < 1520) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 1510 ∨ b = 1511 ∨ b = 1512 ∨ b = 1513 ∨ b = 1514 ∨ b = 1515 ∨ b = 1516 ∨ b = 1517 ∨ b = 1518 ∨ b = 1519 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1510
  · exact block_1511
  · exact block_1512
  · exact block_1513
  · exact block_1514
  · exact block_1515
  · exact block_1516
  · exact block_1517
  · exact block_1518
  · exact block_1519

end BFAsymptotic.ExactNode.CachedNode12
