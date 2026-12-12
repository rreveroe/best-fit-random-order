import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1656 : block 1656 = true := by decide +kernel
private theorem block_1657 : block 1657 = true := by decide +kernel
private theorem block_1658 : block 1658 = true := by decide +kernel
private theorem block_1659 : block 1659 = true := by decide +kernel
private theorem block_1660 : block 1660 = true := by decide +kernel
private theorem block_1661 : block 1661 = true := by decide +kernel
private theorem block_1662 : block 1662 = true := by decide +kernel
private theorem block_1663 : block 1663 = true := by decide +kernel
private theorem block_1664 : block 1664 = true := by decide +kernel

theorem checked_S184 (b : ℕ) (hl : 1656 ≤ b) (hh : b < 1665) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1656 ∨ b = 1657 ∨ b = 1658 ∨ b = 1659 ∨ b = 1660 ∨ b = 1661 ∨ b = 1662 ∨ b = 1663 ∨ b = 1664 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1656
  · exact block_1657
  · exact block_1658
  · exact block_1659
  · exact block_1660
  · exact block_1661
  · exact block_1662
  · exact block_1663
  · exact block_1664

end BFAsymptotic.ExactNode.CachedNode16
