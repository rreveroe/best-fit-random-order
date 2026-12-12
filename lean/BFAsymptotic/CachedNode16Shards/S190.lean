import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1710 : block 1710 = true := by decide +kernel
private theorem block_1711 : block 1711 = true := by decide +kernel
private theorem block_1712 : block 1712 = true := by decide +kernel
private theorem block_1713 : block 1713 = true := by decide +kernel
private theorem block_1714 : block 1714 = true := by decide +kernel
private theorem block_1715 : block 1715 = true := by decide +kernel
private theorem block_1716 : block 1716 = true := by decide +kernel
private theorem block_1717 : block 1717 = true := by decide +kernel
private theorem block_1718 : block 1718 = true := by decide +kernel

theorem checked_S190 (b : ℕ) (hl : 1710 ≤ b) (hh : b < 1719) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1710 ∨ b = 1711 ∨ b = 1712 ∨ b = 1713 ∨ b = 1714 ∨ b = 1715 ∨ b = 1716 ∨ b = 1717 ∨ b = 1718 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1710
  · exact block_1711
  · exact block_1712
  · exact block_1713
  · exact block_1714
  · exact block_1715
  · exact block_1716
  · exact block_1717
  · exact block_1718

end BFAsymptotic.ExactNode.CachedNode16
