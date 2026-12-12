import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_679 : block 679 = true := by decide +kernel
private theorem block_680 : block 680 = true := by decide +kernel
private theorem block_681 : block 681 = true := by decide +kernel
private theorem block_682 : block 682 = true := by decide +kernel
private theorem block_683 : block 683 = true := by decide +kernel
private theorem block_684 : block 684 = true := by decide +kernel
private theorem block_685 : block 685 = true := by decide +kernel

theorem checked_S097 (b : ℕ) (hl : 679 ≤ b) (hh : b < 686) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 679 ∨ b = 680 ∨ b = 681 ∨ b = 682 ∨ b = 683 ∨ b = 684 ∨ b = 685 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_679
  · exact block_680
  · exact block_681
  · exact block_682
  · exact block_683
  · exact block_684
  · exact block_685

end BFAsymptotic.ExactNode.CachedNode15Sorted
