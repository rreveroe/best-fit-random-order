import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1610 : block 1610 = true := by decide +kernel
private theorem block_1611 : block 1611 = true := by decide +kernel
private theorem block_1612 : block 1612 = true := by decide +kernel
private theorem block_1613 : block 1613 = true := by decide +kernel
private theorem block_1614 : block 1614 = true := by decide +kernel
private theorem block_1615 : block 1615 = true := by decide +kernel
private theorem block_1616 : block 1616 = true := by decide +kernel
private theorem block_1617 : block 1617 = true := by decide +kernel
private theorem block_1618 : block 1618 = true := by decide +kernel
private theorem block_1619 : block 1619 = true := by decide +kernel
private theorem block_1620 : block 1620 = true := by decide +kernel
private theorem block_1621 : block 1621 = true := by decide +kernel
private theorem block_1622 : block 1622 = true := by decide +kernel
private theorem block_1623 : block 1623 = true := by decide +kernel

theorem checked_S115 (b : ℕ) (hl : 1610 ≤ b) (hh : b < 1624) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1610 ∨ b = 1611 ∨ b = 1612 ∨ b = 1613 ∨ b = 1614 ∨ b = 1615 ∨ b = 1616 ∨ b = 1617 ∨ b = 1618 ∨ b = 1619 ∨ b = 1620 ∨ b = 1621 ∨ b = 1622 ∨ b = 1623 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1610
  · exact block_1611
  · exact block_1612
  · exact block_1613
  · exact block_1614
  · exact block_1615
  · exact block_1616
  · exact block_1617
  · exact block_1618
  · exact block_1619
  · exact block_1620
  · exact block_1621
  · exact block_1622
  · exact block_1623

end BFAsymptotic.ExactNode.CachedNode22
