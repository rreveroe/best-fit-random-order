import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1512 : block 1512 = true := by decide +kernel
private theorem block_1513 : block 1513 = true := by decide +kernel
private theorem block_1514 : block 1514 = true := by decide +kernel
private theorem block_1515 : block 1515 = true := by decide +kernel
private theorem block_1516 : block 1516 = true := by decide +kernel
private theorem block_1517 : block 1517 = true := by decide +kernel
private theorem block_1518 : block 1518 = true := by decide +kernel
private theorem block_1519 : block 1519 = true := by decide +kernel
private theorem block_1520 : block 1520 = true := by decide +kernel
private theorem block_1521 : block 1521 = true := by decide +kernel
private theorem block_1522 : block 1522 = true := by decide +kernel
private theorem block_1523 : block 1523 = true := by decide +kernel
private theorem block_1524 : block 1524 = true := by decide +kernel
private theorem block_1525 : block 1525 = true := by decide +kernel

theorem checked_S108 (b : ℕ) (hl : 1512 ≤ b) (hh : b < 1526) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1512 ∨ b = 1513 ∨ b = 1514 ∨ b = 1515 ∨ b = 1516 ∨ b = 1517 ∨ b = 1518 ∨ b = 1519 ∨ b = 1520 ∨ b = 1521 ∨ b = 1522 ∨ b = 1523 ∨ b = 1524 ∨ b = 1525 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1512
  · exact block_1513
  · exact block_1514
  · exact block_1515
  · exact block_1516
  · exact block_1517
  · exact block_1518
  · exact block_1519
  · exact block_1520
  · exact block_1521
  · exact block_1522
  · exact block_1523
  · exact block_1524
  · exact block_1525

end BFAsymptotic.ExactNode.CachedNode22
