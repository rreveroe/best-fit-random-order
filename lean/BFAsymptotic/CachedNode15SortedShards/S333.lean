import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2331 : block 2331 = true := by decide +kernel
private theorem block_2332 : block 2332 = true := by decide +kernel
private theorem block_2333 : block 2333 = true := by decide +kernel
private theorem block_2334 : block 2334 = true := by decide +kernel
private theorem block_2335 : block 2335 = true := by decide +kernel
private theorem block_2336 : block 2336 = true := by decide +kernel
private theorem block_2337 : block 2337 = true := by decide +kernel

theorem checked_S333 (b : ℕ) (hl : 2331 ≤ b) (hh : b < 2338) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2331 ∨ b = 2332 ∨ b = 2333 ∨ b = 2334 ∨ b = 2335 ∨ b = 2336 ∨ b = 2337 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2331
  · exact block_2332
  · exact block_2333
  · exact block_2334
  · exact block_2335
  · exact block_2336
  · exact block_2337

end BFAsymptotic.ExactNode.CachedNode15Sorted
