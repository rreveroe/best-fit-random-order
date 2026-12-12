import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2275 : block 2275 = true := by decide +kernel
private theorem block_2276 : block 2276 = true := by decide +kernel
private theorem block_2277 : block 2277 = true := by decide +kernel
private theorem block_2278 : block 2278 = true := by decide +kernel
private theorem block_2279 : block 2279 = true := by decide +kernel
private theorem block_2280 : block 2280 = true := by decide +kernel
private theorem block_2281 : block 2281 = true := by decide +kernel

theorem checked_S325 (b : ℕ) (hl : 2275 ≤ b) (hh : b < 2282) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2275 ∨ b = 2276 ∨ b = 2277 ∨ b = 2278 ∨ b = 2279 ∨ b = 2280 ∨ b = 2281 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2275
  · exact block_2276
  · exact block_2277
  · exact block_2278
  · exact block_2279
  · exact block_2280
  · exact block_2281

end BFAsymptotic.ExactNode.CachedNode15Sorted
