import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1620 : block 1620 = true := by decide +kernel
private theorem block_1621 : block 1621 = true := by decide +kernel
private theorem block_1622 : block 1622 = true := by decide +kernel
private theorem block_1623 : block 1623 = true := by decide +kernel
private theorem block_1624 : block 1624 = true := by decide +kernel
private theorem block_1625 : block 1625 = true := by decide +kernel
private theorem block_1626 : block 1626 = true := by decide +kernel
private theorem block_1627 : block 1627 = true := by decide +kernel
private theorem block_1628 : block 1628 = true := by decide +kernel

theorem checked_S180 (b : ℕ) (hl : 1620 ≤ b) (hh : b < 1629) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1620 ∨ b = 1621 ∨ b = 1622 ∨ b = 1623 ∨ b = 1624 ∨ b = 1625 ∨ b = 1626 ∨ b = 1627 ∨ b = 1628 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1620
  · exact block_1621
  · exact block_1622
  · exact block_1623
  · exact block_1624
  · exact block_1625
  · exact block_1626
  · exact block_1627
  · exact block_1628

end BFAsymptotic.ExactNode.CachedNode16
