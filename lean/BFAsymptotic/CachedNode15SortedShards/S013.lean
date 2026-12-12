import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_91 : block 91 = true := by decide +kernel
private theorem block_92 : block 92 = true := by decide +kernel
private theorem block_93 : block 93 = true := by decide +kernel
private theorem block_94 : block 94 = true := by decide +kernel
private theorem block_95 : block 95 = true := by decide +kernel
private theorem block_96 : block 96 = true := by decide +kernel
private theorem block_97 : block 97 = true := by decide +kernel

theorem checked_S013 (b : ℕ) (hl : 91 ≤ b) (hh : b < 98) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 91 ∨ b = 92 ∨ b = 93 ∨ b = 94 ∨ b = 95 ∨ b = 96 ∨ b = 97 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_91
  · exact block_92
  · exact block_93
  · exact block_94
  · exact block_95
  · exact block_96
  · exact block_97

end BFAsymptotic.ExactNode.CachedNode15Sorted
