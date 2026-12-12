import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1650 : block 1650 = true := by decide +kernel
private theorem block_1651 : block 1651 = true := by decide +kernel
private theorem block_1652 : block 1652 = true := by decide +kernel
private theorem block_1653 : block 1653 = true := by decide +kernel
private theorem block_1654 : block 1654 = true := by decide +kernel
private theorem block_1655 : block 1655 = true := by decide +kernel
private theorem block_1656 : block 1656 = true := by decide +kernel
private theorem block_1657 : block 1657 = true := by decide +kernel
private theorem block_1658 : block 1658 = true := by decide +kernel
private theorem block_1659 : block 1659 = true := by decide +kernel

theorem checked_S165 (b : ℕ) (hl : 1650 ≤ b) (hh : b < 1660) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 1650 ∨ b = 1651 ∨ b = 1652 ∨ b = 1653 ∨ b = 1654 ∨ b = 1655 ∨ b = 1656 ∨ b = 1657 ∨ b = 1658 ∨ b = 1659 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1650
  · exact block_1651
  · exact block_1652
  · exact block_1653
  · exact block_1654
  · exact block_1655
  · exact block_1656
  · exact block_1657
  · exact block_1658
  · exact block_1659

end BFAsymptotic.ExactNode.CachedNode12
