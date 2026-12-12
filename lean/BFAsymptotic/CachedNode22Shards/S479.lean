import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6706 : block 6706 = true := by decide +kernel
private theorem block_6707 : block 6707 = true := by decide +kernel
private theorem block_6708 : block 6708 = true := by decide +kernel
private theorem block_6709 : block 6709 = true := by decide +kernel
private theorem block_6710 : block 6710 = true := by decide +kernel
private theorem block_6711 : block 6711 = true := by decide +kernel
private theorem block_6712 : block 6712 = true := by decide +kernel
private theorem block_6713 : block 6713 = true := by decide +kernel
private theorem block_6714 : block 6714 = true := by decide +kernel
private theorem block_6715 : block 6715 = true := by decide +kernel
private theorem block_6716 : block 6716 = true := by decide +kernel
private theorem block_6717 : block 6717 = true := by decide +kernel
private theorem block_6718 : block 6718 = true := by decide +kernel
private theorem block_6719 : block 6719 = true := by decide +kernel

theorem checked_S479 (b : ℕ) (hl : 6706 ≤ b) (hh : b < 6720) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6706 ∨ b = 6707 ∨ b = 6708 ∨ b = 6709 ∨ b = 6710 ∨ b = 6711 ∨ b = 6712 ∨ b = 6713 ∨ b = 6714 ∨ b = 6715 ∨ b = 6716 ∨ b = 6717 ∨ b = 6718 ∨ b = 6719 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6706
  · exact block_6707
  · exact block_6708
  · exact block_6709
  · exact block_6710
  · exact block_6711
  · exact block_6712
  · exact block_6713
  · exact block_6714
  · exact block_6715
  · exact block_6716
  · exact block_6717
  · exact block_6718
  · exact block_6719

end BFAsymptotic.ExactNode.CachedNode22
