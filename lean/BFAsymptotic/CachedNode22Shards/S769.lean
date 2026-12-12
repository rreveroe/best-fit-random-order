import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10766 : block 10766 = true := by decide +kernel
private theorem block_10767 : block 10767 = true := by decide +kernel
private theorem block_10768 : block 10768 = true := by decide +kernel
private theorem block_10769 : block 10769 = true := by decide +kernel
private theorem block_10770 : block 10770 = true := by decide +kernel
private theorem block_10771 : block 10771 = true := by decide +kernel
private theorem block_10772 : block 10772 = true := by decide +kernel
private theorem block_10773 : block 10773 = true := by decide +kernel
private theorem block_10774 : block 10774 = true := by decide +kernel
private theorem block_10775 : block 10775 = true := by decide +kernel
private theorem block_10776 : block 10776 = true := by decide +kernel
private theorem block_10777 : block 10777 = true := by decide +kernel
private theorem block_10778 : block 10778 = true := by decide +kernel
private theorem block_10779 : block 10779 = true := by decide +kernel

theorem checked_S769 (b : ℕ) (hl : 10766 ≤ b) (hh : b < 10780) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10766 ∨ b = 10767 ∨ b = 10768 ∨ b = 10769 ∨ b = 10770 ∨ b = 10771 ∨ b = 10772 ∨ b = 10773 ∨ b = 10774 ∨ b = 10775 ∨ b = 10776 ∨ b = 10777 ∨ b = 10778 ∨ b = 10779 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10766
  · exact block_10767
  · exact block_10768
  · exact block_10769
  · exact block_10770
  · exact block_10771
  · exact block_10772
  · exact block_10773
  · exact block_10774
  · exact block_10775
  · exact block_10776
  · exact block_10777
  · exact block_10778
  · exact block_10779

end BFAsymptotic.ExactNode.CachedNode22
