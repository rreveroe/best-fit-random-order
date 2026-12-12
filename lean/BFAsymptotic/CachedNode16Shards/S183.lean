import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1647 : block 1647 = true := by decide +kernel
private theorem block_1648 : block 1648 = true := by decide +kernel
private theorem block_1649 : block 1649 = true := by decide +kernel
private theorem block_1650 : block 1650 = true := by decide +kernel
private theorem block_1651 : block 1651 = true := by decide +kernel
private theorem block_1652 : block 1652 = true := by decide +kernel
private theorem block_1653 : block 1653 = true := by decide +kernel
private theorem block_1654 : block 1654 = true := by decide +kernel
private theorem block_1655 : block 1655 = true := by decide +kernel

theorem checked_S183 (b : ℕ) (hl : 1647 ≤ b) (hh : b < 1656) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1647 ∨ b = 1648 ∨ b = 1649 ∨ b = 1650 ∨ b = 1651 ∨ b = 1652 ∨ b = 1653 ∨ b = 1654 ∨ b = 1655 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1647
  · exact block_1648
  · exact block_1649
  · exact block_1650
  · exact block_1651
  · exact block_1652
  · exact block_1653
  · exact block_1654
  · exact block_1655

end BFAsymptotic.ExactNode.CachedNode16
