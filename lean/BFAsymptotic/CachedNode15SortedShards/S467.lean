import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3269 : block 3269 = true := by decide +kernel
private theorem block_3270 : block 3270 = true := by decide +kernel
private theorem block_3271 : block 3271 = true := by decide +kernel
private theorem block_3272 : block 3272 = true := by decide +kernel
private theorem block_3273 : block 3273 = true := by decide +kernel
private theorem block_3274 : block 3274 = true := by decide +kernel
private theorem block_3275 : block 3275 = true := by decide +kernel

theorem checked_S467 (b : ℕ) (hl : 3269 ≤ b) (hh : b < 3276) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3269 ∨ b = 3270 ∨ b = 3271 ∨ b = 3272 ∨ b = 3273 ∨ b = 3274 ∨ b = 3275 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3269
  · exact block_3270
  · exact block_3271
  · exact block_3272
  · exact block_3273
  · exact block_3274
  · exact block_3275

end BFAsymptotic.ExactNode.CachedNode15Sorted
