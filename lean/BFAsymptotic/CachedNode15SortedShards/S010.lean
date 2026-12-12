import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_70 : block 70 = true := by decide +kernel
private theorem block_71 : block 71 = true := by decide +kernel
private theorem block_72 : block 72 = true := by decide +kernel
private theorem block_73 : block 73 = true := by decide +kernel
private theorem block_74 : block 74 = true := by decide +kernel
private theorem block_75 : block 75 = true := by decide +kernel
private theorem block_76 : block 76 = true := by decide +kernel

theorem checked_S010 (b : ℕ) (hl : 70 ≤ b) (hh : b < 77) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 70 ∨ b = 71 ∨ b = 72 ∨ b = 73 ∨ b = 74 ∨ b = 75 ∨ b = 76 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_70
  · exact block_71
  · exact block_72
  · exact block_73
  · exact block_74
  · exact block_75
  · exact block_76

end BFAsymptotic.ExactNode.CachedNode15Sorted
