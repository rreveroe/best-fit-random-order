import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1722 : block 1722 = true := by decide +kernel
private theorem block_1723 : block 1723 = true := by decide +kernel
private theorem block_1724 : block 1724 = true := by decide +kernel
private theorem block_1725 : block 1725 = true := by decide +kernel
private theorem block_1726 : block 1726 = true := by decide +kernel
private theorem block_1727 : block 1727 = true := by decide +kernel
private theorem block_1728 : block 1728 = true := by decide +kernel
private theorem block_1729 : block 1729 = true := by decide +kernel
private theorem block_1730 : block 1730 = true := by decide +kernel
private theorem block_1731 : block 1731 = true := by decide +kernel
private theorem block_1732 : block 1732 = true := by decide +kernel
private theorem block_1733 : block 1733 = true := by decide +kernel
private theorem block_1734 : block 1734 = true := by decide +kernel
private theorem block_1735 : block 1735 = true := by decide +kernel

theorem checked_S123 (b : ℕ) (hl : 1722 ≤ b) (hh : b < 1736) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1722 ∨ b = 1723 ∨ b = 1724 ∨ b = 1725 ∨ b = 1726 ∨ b = 1727 ∨ b = 1728 ∨ b = 1729 ∨ b = 1730 ∨ b = 1731 ∨ b = 1732 ∨ b = 1733 ∨ b = 1734 ∨ b = 1735 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1722
  · exact block_1723
  · exact block_1724
  · exact block_1725
  · exact block_1726
  · exact block_1727
  · exact block_1728
  · exact block_1729
  · exact block_1730
  · exact block_1731
  · exact block_1732
  · exact block_1733
  · exact block_1734
  · exact block_1735

end BFAsymptotic.ExactNode.CachedNode22
