import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_756 : block 756 = true := by decide +kernel
private theorem block_757 : block 757 = true := by decide +kernel
private theorem block_758 : block 758 = true := by decide +kernel
private theorem block_759 : block 759 = true := by decide +kernel
private theorem block_760 : block 760 = true := by decide +kernel
private theorem block_761 : block 761 = true := by decide +kernel
private theorem block_762 : block 762 = true := by decide +kernel

theorem checked_S108 (b : ℕ) (hl : 756 ≤ b) (hh : b < 763) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 756 ∨ b = 757 ∨ b = 758 ∨ b = 759 ∨ b = 760 ∨ b = 761 ∨ b = 762 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_756
  · exact block_757
  · exact block_758
  · exact block_759
  · exact block_760
  · exact block_761
  · exact block_762

end BFAsymptotic.ExactNode.CachedNode15Sorted
