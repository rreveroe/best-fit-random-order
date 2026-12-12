import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2296 : block 2296 = true := by decide +kernel
private theorem block_2297 : block 2297 = true := by decide +kernel
private theorem block_2298 : block 2298 = true := by decide +kernel
private theorem block_2299 : block 2299 = true := by decide +kernel
private theorem block_2300 : block 2300 = true := by decide +kernel
private theorem block_2301 : block 2301 = true := by decide +kernel
private theorem block_2302 : block 2302 = true := by decide +kernel

theorem checked_S328 (b : ℕ) (hl : 2296 ≤ b) (hh : b < 2303) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2296 ∨ b = 2297 ∨ b = 2298 ∨ b = 2299 ∨ b = 2300 ∨ b = 2301 ∨ b = 2302 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2296
  · exact block_2297
  · exact block_2298
  · exact block_2299
  · exact block_2300
  · exact block_2301
  · exact block_2302

end BFAsymptotic.ExactNode.CachedNode15Sorted
