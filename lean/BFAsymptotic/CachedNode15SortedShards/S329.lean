import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2303 : block 2303 = true := by decide +kernel
private theorem block_2304 : block 2304 = true := by decide +kernel
private theorem block_2305 : block 2305 = true := by decide +kernel
private theorem block_2306 : block 2306 = true := by decide +kernel
private theorem block_2307 : block 2307 = true := by decide +kernel
private theorem block_2308 : block 2308 = true := by decide +kernel
private theorem block_2309 : block 2309 = true := by decide +kernel

theorem checked_S329 (b : ℕ) (hl : 2303 ≤ b) (hh : b < 2310) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2303 ∨ b = 2304 ∨ b = 2305 ∨ b = 2306 ∨ b = 2307 ∨ b = 2308 ∨ b = 2309 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2303
  · exact block_2304
  · exact block_2305
  · exact block_2306
  · exact block_2307
  · exact block_2308
  · exact block_2309

end BFAsymptotic.ExactNode.CachedNode15Sorted
