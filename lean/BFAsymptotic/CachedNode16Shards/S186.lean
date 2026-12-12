import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1674 : block 1674 = true := by decide +kernel
private theorem block_1675 : block 1675 = true := by decide +kernel
private theorem block_1676 : block 1676 = true := by decide +kernel
private theorem block_1677 : block 1677 = true := by decide +kernel
private theorem block_1678 : block 1678 = true := by decide +kernel
private theorem block_1679 : block 1679 = true := by decide +kernel
private theorem block_1680 : block 1680 = true := by decide +kernel
private theorem block_1681 : block 1681 = true := by decide +kernel
private theorem block_1682 : block 1682 = true := by decide +kernel

theorem checked_S186 (b : ℕ) (hl : 1674 ≤ b) (hh : b < 1683) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1674 ∨ b = 1675 ∨ b = 1676 ∨ b = 1677 ∨ b = 1678 ∨ b = 1679 ∨ b = 1680 ∨ b = 1681 ∨ b = 1682 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1674
  · exact block_1675
  · exact block_1676
  · exact block_1677
  · exact block_1678
  · exact block_1679
  · exact block_1680
  · exact block_1681
  · exact block_1682

end BFAsymptotic.ExactNode.CachedNode16
