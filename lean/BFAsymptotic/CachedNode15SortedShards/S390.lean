import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2730 : block 2730 = true := by decide +kernel
private theorem block_2731 : block 2731 = true := by decide +kernel
private theorem block_2732 : block 2732 = true := by decide +kernel
private theorem block_2733 : block 2733 = true := by decide +kernel
private theorem block_2734 : block 2734 = true := by decide +kernel
private theorem block_2735 : block 2735 = true := by decide +kernel
private theorem block_2736 : block 2736 = true := by decide +kernel

theorem checked_S390 (b : ℕ) (hl : 2730 ≤ b) (hh : b < 2737) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2730 ∨ b = 2731 ∨ b = 2732 ∨ b = 2733 ∨ b = 2734 ∨ b = 2735 ∨ b = 2736 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2730
  · exact block_2731
  · exact block_2732
  · exact block_2733
  · exact block_2734
  · exact block_2735
  · exact block_2736

end BFAsymptotic.ExactNode.CachedNode15Sorted
