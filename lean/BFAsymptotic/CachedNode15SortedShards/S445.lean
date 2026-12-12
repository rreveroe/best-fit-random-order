import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3115 : block 3115 = true := by decide +kernel
private theorem block_3116 : block 3116 = true := by decide +kernel
private theorem block_3117 : block 3117 = true := by decide +kernel
private theorem block_3118 : block 3118 = true := by decide +kernel
private theorem block_3119 : block 3119 = true := by decide +kernel
private theorem block_3120 : block 3120 = true := by decide +kernel
private theorem block_3121 : block 3121 = true := by decide +kernel

theorem checked_S445 (b : ℕ) (hl : 3115 ≤ b) (hh : b < 3122) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3115 ∨ b = 3116 ∨ b = 3117 ∨ b = 3118 ∨ b = 3119 ∨ b = 3120 ∨ b = 3121 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3115
  · exact block_3116
  · exact block_3117
  · exact block_3118
  · exact block_3119
  · exact block_3120
  · exact block_3121

end BFAsymptotic.ExactNode.CachedNode15Sorted
