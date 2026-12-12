import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_84 : block 84 = true := by decide +kernel
private theorem block_85 : block 85 = true := by decide +kernel
private theorem block_86 : block 86 = true := by decide +kernel
private theorem block_87 : block 87 = true := by decide +kernel
private theorem block_88 : block 88 = true := by decide +kernel
private theorem block_89 : block 89 = true := by decide +kernel
private theorem block_90 : block 90 = true := by decide +kernel

theorem checked_S012 (b : ℕ) (hl : 84 ≤ b) (hh : b < 91) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 84 ∨ b = 85 ∨ b = 86 ∨ b = 87 ∨ b = 88 ∨ b = 89 ∨ b = 90 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_84
  · exact block_85
  · exact block_86
  · exact block_87
  · exact block_88
  · exact block_89
  · exact block_90

end BFAsymptotic.ExactNode.CachedNode15Sorted
