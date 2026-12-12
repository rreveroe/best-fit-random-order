import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1773 : block 1773 = true := by decide +kernel
private theorem block_1774 : block 1774 = true := by decide +kernel
private theorem block_1775 : block 1775 = true := by decide +kernel
private theorem block_1776 : block 1776 = true := by decide +kernel
private theorem block_1777 : block 1777 = true := by decide +kernel
private theorem block_1778 : block 1778 = true := by decide +kernel
private theorem block_1779 : block 1779 = true := by decide +kernel
private theorem block_1780 : block 1780 = true := by decide +kernel
private theorem block_1781 : block 1781 = true := by decide +kernel

theorem checked_S197 (b : ℕ) (hl : 1773 ≤ b) (hh : b < 1782) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1773 ∨ b = 1774 ∨ b = 1775 ∨ b = 1776 ∨ b = 1777 ∨ b = 1778 ∨ b = 1779 ∨ b = 1780 ∨ b = 1781 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1773
  · exact block_1774
  · exact block_1775
  · exact block_1776
  · exact block_1777
  · exact block_1778
  · exact block_1779
  · exact block_1780
  · exact block_1781

end BFAsymptotic.ExactNode.CachedNode16
