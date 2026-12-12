import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1764 : block 1764 = true := by decide +kernel
private theorem block_1765 : block 1765 = true := by decide +kernel
private theorem block_1766 : block 1766 = true := by decide +kernel
private theorem block_1767 : block 1767 = true := by decide +kernel
private theorem block_1768 : block 1768 = true := by decide +kernel
private theorem block_1769 : block 1769 = true := by decide +kernel
private theorem block_1770 : block 1770 = true := by decide +kernel
private theorem block_1771 : block 1771 = true := by decide +kernel
private theorem block_1772 : block 1772 = true := by decide +kernel

theorem checked_S196 (b : ℕ) (hl : 1764 ≤ b) (hh : b < 1773) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1764 ∨ b = 1765 ∨ b = 1766 ∨ b = 1767 ∨ b = 1768 ∨ b = 1769 ∨ b = 1770 ∨ b = 1771 ∨ b = 1772 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1764
  · exact block_1765
  · exact block_1766
  · exact block_1767
  · exact block_1768
  · exact block_1769
  · exact block_1770
  · exact block_1771
  · exact block_1772

end BFAsymptotic.ExactNode.CachedNode16
