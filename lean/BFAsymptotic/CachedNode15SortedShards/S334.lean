import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2338 : block 2338 = true := by decide +kernel
private theorem block_2339 : block 2339 = true := by decide +kernel
private theorem block_2340 : block 2340 = true := by decide +kernel
private theorem block_2341 : block 2341 = true := by decide +kernel
private theorem block_2342 : block 2342 = true := by decide +kernel
private theorem block_2343 : block 2343 = true := by decide +kernel
private theorem block_2344 : block 2344 = true := by decide +kernel

theorem checked_S334 (b : ℕ) (hl : 2338 ≤ b) (hh : b < 2345) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2338 ∨ b = 2339 ∨ b = 2340 ∨ b = 2341 ∨ b = 2342 ∨ b = 2343 ∨ b = 2344 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2338
  · exact block_2339
  · exact block_2340
  · exact block_2341
  · exact block_2342
  · exact block_2343
  · exact block_2344

end BFAsymptotic.ExactNode.CachedNode15Sorted
