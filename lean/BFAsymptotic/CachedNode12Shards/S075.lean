import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_750 : block 750 = true := by decide +kernel
private theorem block_751 : block 751 = true := by decide +kernel
private theorem block_752 : block 752 = true := by decide +kernel
private theorem block_753 : block 753 = true := by decide +kernel
private theorem block_754 : block 754 = true := by decide +kernel
private theorem block_755 : block 755 = true := by decide +kernel
private theorem block_756 : block 756 = true := by decide +kernel
private theorem block_757 : block 757 = true := by decide +kernel
private theorem block_758 : block 758 = true := by decide +kernel
private theorem block_759 : block 759 = true := by decide +kernel

theorem checked_S075 (b : ℕ) (hl : 750 ≤ b) (hh : b < 760) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 750 ∨ b = 751 ∨ b = 752 ∨ b = 753 ∨ b = 754 ∨ b = 755 ∨ b = 756 ∨ b = 757 ∨ b = 758 ∨ b = 759 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_750
  · exact block_751
  · exact block_752
  · exact block_753
  · exact block_754
  · exact block_755
  · exact block_756
  · exact block_757
  · exact block_758
  · exact block_759

end BFAsymptotic.ExactNode.CachedNode12
