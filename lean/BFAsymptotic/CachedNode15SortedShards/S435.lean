import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3045 : block 3045 = true := by decide +kernel
private theorem block_3046 : block 3046 = true := by decide +kernel
private theorem block_3047 : block 3047 = true := by decide +kernel
private theorem block_3048 : block 3048 = true := by decide +kernel
private theorem block_3049 : block 3049 = true := by decide +kernel
private theorem block_3050 : block 3050 = true := by decide +kernel
private theorem block_3051 : block 3051 = true := by decide +kernel

theorem checked_S435 (b : ℕ) (hl : 3045 ≤ b) (hh : b < 3052) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3045 ∨ b = 3046 ∨ b = 3047 ∨ b = 3048 ∨ b = 3049 ∨ b = 3050 ∨ b = 3051 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3045
  · exact block_3046
  · exact block_3047
  · exact block_3048
  · exact block_3049
  · exact block_3050
  · exact block_3051

end BFAsymptotic.ExactNode.CachedNode15Sorted
