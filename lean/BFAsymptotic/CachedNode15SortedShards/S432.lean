import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3024 : block 3024 = true := by decide +kernel
private theorem block_3025 : block 3025 = true := by decide +kernel
private theorem block_3026 : block 3026 = true := by decide +kernel
private theorem block_3027 : block 3027 = true := by decide +kernel
private theorem block_3028 : block 3028 = true := by decide +kernel
private theorem block_3029 : block 3029 = true := by decide +kernel
private theorem block_3030 : block 3030 = true := by decide +kernel

theorem checked_S432 (b : ℕ) (hl : 3024 ≤ b) (hh : b < 3031) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3024 ∨ b = 3025 ∨ b = 3026 ∨ b = 3027 ∨ b = 3028 ∨ b = 3029 ∨ b = 3030 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3024
  · exact block_3025
  · exact block_3026
  · exact block_3027
  · exact block_3028
  · exact block_3029
  · exact block_3030

end BFAsymptotic.ExactNode.CachedNode15Sorted
