import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1750 : block 1750 = true := by decide +kernel
private theorem block_1751 : block 1751 = true := by decide +kernel
private theorem block_1752 : block 1752 = true := by decide +kernel
private theorem block_1753 : block 1753 = true := by decide +kernel
private theorem block_1754 : block 1754 = true := by decide +kernel
private theorem block_1755 : block 1755 = true := by decide +kernel
private theorem block_1756 : block 1756 = true := by decide +kernel
private theorem block_1757 : block 1757 = true := by decide +kernel
private theorem block_1758 : block 1758 = true := by decide +kernel
private theorem block_1759 : block 1759 = true := by decide +kernel
private theorem block_1760 : block 1760 = true := by decide +kernel
private theorem block_1761 : block 1761 = true := by decide +kernel
private theorem block_1762 : block 1762 = true := by decide +kernel
private theorem block_1763 : block 1763 = true := by decide +kernel

theorem checked_S125 (b : ℕ) (hl : 1750 ≤ b) (hh : b < 1764) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1750 ∨ b = 1751 ∨ b = 1752 ∨ b = 1753 ∨ b = 1754 ∨ b = 1755 ∨ b = 1756 ∨ b = 1757 ∨ b = 1758 ∨ b = 1759 ∨ b = 1760 ∨ b = 1761 ∨ b = 1762 ∨ b = 1763 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1750
  · exact block_1751
  · exact block_1752
  · exact block_1753
  · exact block_1754
  · exact block_1755
  · exact block_1756
  · exact block_1757
  · exact block_1758
  · exact block_1759
  · exact block_1760
  · exact block_1761
  · exact block_1762
  · exact block_1763

end BFAsymptotic.ExactNode.CachedNode22
