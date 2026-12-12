import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_765 : block 765 = true := by decide +kernel
private theorem block_766 : block 766 = true := by decide +kernel
private theorem block_767 : block 767 = true := by decide +kernel
private theorem block_768 : block 768 = true := by decide +kernel
private theorem block_769 : block 769 = true := by decide +kernel
private theorem block_770 : block 770 = true := by decide +kernel
private theorem block_771 : block 771 = true := by decide +kernel
private theorem block_772 : block 772 = true := by decide +kernel
private theorem block_773 : block 773 = true := by decide +kernel

theorem checked_S085 (b : ℕ) (hl : 765 ≤ b) (hh : b < 774) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 765 ∨ b = 766 ∨ b = 767 ∨ b = 768 ∨ b = 769 ∨ b = 770 ∨ b = 771 ∨ b = 772 ∨ b = 773 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_765
  · exact block_766
  · exact block_767
  · exact block_768
  · exact block_769
  · exact block_770
  · exact block_771
  · exact block_772
  · exact block_773

end BFAsymptotic.ExactNode.CachedNode16
