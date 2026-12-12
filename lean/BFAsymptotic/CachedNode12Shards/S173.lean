import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1730 : block 1730 = true := by decide +kernel
private theorem block_1731 : block 1731 = true := by decide +kernel
private theorem block_1732 : block 1732 = true := by decide +kernel
private theorem block_1733 : block 1733 = true := by decide +kernel
private theorem block_1734 : block 1734 = true := by decide +kernel
private theorem block_1735 : block 1735 = true := by decide +kernel
private theorem block_1736 : block 1736 = true := by decide +kernel
private theorem block_1737 : block 1737 = true := by decide +kernel
private theorem block_1738 : block 1738 = true := by decide +kernel
private theorem block_1739 : block 1739 = true := by decide +kernel

theorem checked_S173 (b : ℕ) (hl : 1730 ≤ b) (hh : b < 1740) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 1730 ∨ b = 1731 ∨ b = 1732 ∨ b = 1733 ∨ b = 1734 ∨ b = 1735 ∨ b = 1736 ∨ b = 1737 ∨ b = 1738 ∨ b = 1739 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1730
  · exact block_1731
  · exact block_1732
  · exact block_1733
  · exact block_1734
  · exact block_1735
  · exact block_1736
  · exact block_1737
  · exact block_1738
  · exact block_1739

end BFAsymptotic.ExactNode.CachedNode12
