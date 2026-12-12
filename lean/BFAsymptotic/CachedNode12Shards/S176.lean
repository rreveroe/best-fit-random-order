import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1760 : block 1760 = true := by decide +kernel
private theorem block_1761 : block 1761 = true := by decide +kernel
private theorem block_1762 : block 1762 = true := by decide +kernel
private theorem block_1763 : block 1763 = true := by decide +kernel
private theorem block_1764 : block 1764 = true := by decide +kernel
private theorem block_1765 : block 1765 = true := by decide +kernel
private theorem block_1766 : block 1766 = true := by decide +kernel
private theorem block_1767 : block 1767 = true := by decide +kernel
private theorem block_1768 : block 1768 = true := by decide +kernel
private theorem block_1769 : block 1769 = true := by decide +kernel

theorem checked_S176 (b : ℕ) (hl : 1760 ≤ b) (hh : b < 1770) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 1760 ∨ b = 1761 ∨ b = 1762 ∨ b = 1763 ∨ b = 1764 ∨ b = 1765 ∨ b = 1766 ∨ b = 1767 ∨ b = 1768 ∨ b = 1769 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1760
  · exact block_1761
  · exact block_1762
  · exact block_1763
  · exact block_1764
  · exact block_1765
  · exact block_1766
  · exact block_1767
  · exact block_1768
  · exact block_1769

end BFAsymptotic.ExactNode.CachedNode12
