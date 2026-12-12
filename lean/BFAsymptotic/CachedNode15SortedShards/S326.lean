import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2282 : block 2282 = true := by decide +kernel
private theorem block_2283 : block 2283 = true := by decide +kernel
private theorem block_2284 : block 2284 = true := by decide +kernel
private theorem block_2285 : block 2285 = true := by decide +kernel
private theorem block_2286 : block 2286 = true := by decide +kernel
private theorem block_2287 : block 2287 = true := by decide +kernel
private theorem block_2288 : block 2288 = true := by decide +kernel

theorem checked_S326 (b : ℕ) (hl : 2282 ≤ b) (hh : b < 2289) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2282 ∨ b = 2283 ∨ b = 2284 ∨ b = 2285 ∨ b = 2286 ∨ b = 2287 ∨ b = 2288 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2282
  · exact block_2283
  · exact block_2284
  · exact block_2285
  · exact block_2286
  · exact block_2287
  · exact block_2288

end BFAsymptotic.ExactNode.CachedNode15Sorted
