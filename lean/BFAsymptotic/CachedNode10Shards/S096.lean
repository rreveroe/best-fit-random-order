import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_768 : block 768 = true := by decide +kernel
private theorem block_769 : block 769 = true := by decide +kernel
private theorem block_770 : block 770 = true := by decide +kernel
private theorem block_771 : block 771 = true := by decide +kernel
private theorem block_772 : block 772 = true := by decide +kernel
private theorem block_773 : block 773 = true := by decide +kernel
private theorem block_774 : block 774 = true := by decide +kernel
private theorem block_775 : block 775 = true := by decide +kernel

theorem checked_S096 (b : ℕ) (hl : 768 ≤ b) (hh : b < 776) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 768 ∨ b = 769 ∨ b = 770 ∨ b = 771 ∨ b = 772 ∨ b = 773 ∨ b = 774 ∨ b = 775 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_768
  · exact block_769
  · exact block_770
  · exact block_771
  · exact block_772
  · exact block_773
  · exact block_774
  · exact block_775

end BFAsymptotic.ExactNode.CachedNode10
