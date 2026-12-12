import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1770 : block 1770 = true := by decide +kernel
private theorem block_1771 : block 1771 = true := by decide +kernel
private theorem block_1772 : block 1772 = true := by decide +kernel
private theorem block_1773 : block 1773 = true := by decide +kernel
private theorem block_1774 : block 1774 = true := by decide +kernel
private theorem block_1775 : block 1775 = true := by decide +kernel
private theorem block_1776 : block 1776 = true := by decide +kernel
private theorem block_1777 : block 1777 = true := by decide +kernel
private theorem block_1778 : block 1778 = true := by decide +kernel
private theorem block_1779 : block 1779 = true := by decide +kernel

theorem checked_S177 (b : ℕ) (hl : 1770 ≤ b) (hh : b < 1780) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 1770 ∨ b = 1771 ∨ b = 1772 ∨ b = 1773 ∨ b = 1774 ∨ b = 1775 ∨ b = 1776 ∨ b = 1777 ∨ b = 1778 ∨ b = 1779 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1770
  · exact block_1771
  · exact block_1772
  · exact block_1773
  · exact block_1774
  · exact block_1775
  · exact block_1776
  · exact block_1777
  · exact block_1778
  · exact block_1779

end BFAsymptotic.ExactNode.CachedNode12
