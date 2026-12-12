import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_714 : block 714 = true := by decide +kernel
private theorem block_715 : block 715 = true := by decide +kernel
private theorem block_716 : block 716 = true := by decide +kernel
private theorem block_717 : block 717 = true := by decide +kernel
private theorem block_718 : block 718 = true := by decide +kernel
private theorem block_719 : block 719 = true := by decide +kernel
private theorem block_720 : block 720 = true := by decide +kernel

theorem checked_S102 (b : ℕ) (hl : 714 ≤ b) (hh : b < 721) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 714 ∨ b = 715 ∨ b = 716 ∨ b = 717 ∨ b = 718 ∨ b = 719 ∨ b = 720 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_714
  · exact block_715
  · exact block_716
  · exact block_717
  · exact block_718
  · exact block_719
  · exact block_720

end BFAsymptotic.ExactNode.CachedNode15Sorted
