import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1719 : block 1719 = true := by decide +kernel
private theorem block_1720 : block 1720 = true := by decide +kernel
private theorem block_1721 : block 1721 = true := by decide +kernel
private theorem block_1722 : block 1722 = true := by decide +kernel
private theorem block_1723 : block 1723 = true := by decide +kernel
private theorem block_1724 : block 1724 = true := by decide +kernel
private theorem block_1725 : block 1725 = true := by decide +kernel
private theorem block_1726 : block 1726 = true := by decide +kernel
private theorem block_1727 : block 1727 = true := by decide +kernel

theorem checked_S191 (b : ℕ) (hl : 1719 ≤ b) (hh : b < 1728) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1719 ∨ b = 1720 ∨ b = 1721 ∨ b = 1722 ∨ b = 1723 ∨ b = 1724 ∨ b = 1725 ∨ b = 1726 ∨ b = 1727 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1719
  · exact block_1720
  · exact block_1721
  · exact block_1722
  · exact block_1723
  · exact block_1724
  · exact block_1725
  · exact block_1726
  · exact block_1727

end BFAsymptotic.ExactNode.CachedNode16
