import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_77 : block 77 = true := by decide +kernel
private theorem block_78 : block 78 = true := by decide +kernel
private theorem block_79 : block 79 = true := by decide +kernel
private theorem block_80 : block 80 = true := by decide +kernel
private theorem block_81 : block 81 = true := by decide +kernel
private theorem block_82 : block 82 = true := by decide +kernel
private theorem block_83 : block 83 = true := by decide +kernel

theorem checked_S011 (b : ℕ) (hl : 77 ≤ b) (hh : b < 84) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 77 ∨ b = 78 ∨ b = 79 ∨ b = 80 ∨ b = 81 ∨ b = 82 ∨ b = 83 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_77
  · exact block_78
  · exact block_79
  · exact block_80
  · exact block_81
  · exact block_82
  · exact block_83

end BFAsymptotic.ExactNode.CachedNode15Sorted
