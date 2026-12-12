import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2079 : block 2079 = true := by decide +kernel
private theorem block_2080 : block 2080 = true := by decide +kernel
private theorem block_2081 : block 2081 = true := by decide +kernel
private theorem block_2082 : block 2082 = true := by decide +kernel
private theorem block_2083 : block 2083 = true := by decide +kernel
private theorem block_2084 : block 2084 = true := by decide +kernel
private theorem block_2085 : block 2085 = true := by decide +kernel

theorem checked_S297 (b : ℕ) (hl : 2079 ≤ b) (hh : b < 2086) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2079 ∨ b = 2080 ∨ b = 2081 ∨ b = 2082 ∨ b = 2083 ∨ b = 2084 ∨ b = 2085 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2079
  · exact block_2080
  · exact block_2081
  · exact block_2082
  · exact block_2083
  · exact block_2084
  · exact block_2085

end BFAsymptotic.ExactNode.CachedNode15Sorted
