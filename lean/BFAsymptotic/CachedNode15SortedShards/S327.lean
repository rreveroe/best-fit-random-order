import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2289 : block 2289 = true := by decide +kernel
private theorem block_2290 : block 2290 = true := by decide +kernel
private theorem block_2291 : block 2291 = true := by decide +kernel
private theorem block_2292 : block 2292 = true := by decide +kernel
private theorem block_2293 : block 2293 = true := by decide +kernel
private theorem block_2294 : block 2294 = true := by decide +kernel
private theorem block_2295 : block 2295 = true := by decide +kernel

theorem checked_S327 (b : ℕ) (hl : 2289 ≤ b) (hh : b < 2296) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2289 ∨ b = 2290 ∨ b = 2291 ∨ b = 2292 ∨ b = 2293 ∨ b = 2294 ∨ b = 2295 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2289
  · exact block_2290
  · exact block_2291
  · exact block_2292
  · exact block_2293
  · exact block_2294
  · exact block_2295

end BFAsymptotic.ExactNode.CachedNode15Sorted
