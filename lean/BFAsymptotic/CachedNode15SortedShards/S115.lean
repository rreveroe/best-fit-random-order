import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_805 : block 805 = true := by decide +kernel
private theorem block_806 : block 806 = true := by decide +kernel
private theorem block_807 : block 807 = true := by decide +kernel
private theorem block_808 : block 808 = true := by decide +kernel
private theorem block_809 : block 809 = true := by decide +kernel
private theorem block_810 : block 810 = true := by decide +kernel
private theorem block_811 : block 811 = true := by decide +kernel

theorem checked_S115 (b : ℕ) (hl : 805 ≤ b) (hh : b < 812) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 805 ∨ b = 806 ∨ b = 807 ∨ b = 808 ∨ b = 809 ∨ b = 810 ∨ b = 811 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_805
  · exact block_806
  · exact block_807
  · exact block_808
  · exact block_809
  · exact block_810
  · exact block_811

end BFAsymptotic.ExactNode.CachedNode15Sorted
