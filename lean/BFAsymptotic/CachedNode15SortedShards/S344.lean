import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2408 : block 2408 = true := by decide +kernel
private theorem block_2409 : block 2409 = true := by decide +kernel
private theorem block_2410 : block 2410 = true := by decide +kernel
private theorem block_2411 : block 2411 = true := by decide +kernel
private theorem block_2412 : block 2412 = true := by decide +kernel
private theorem block_2413 : block 2413 = true := by decide +kernel
private theorem block_2414 : block 2414 = true := by decide +kernel

theorem checked_S344 (b : ℕ) (hl : 2408 ≤ b) (hh : b < 2415) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2408 ∨ b = 2409 ∨ b = 2410 ∨ b = 2411 ∨ b = 2412 ∨ b = 2413 ∨ b = 2414 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2408
  · exact block_2409
  · exact block_2410
  · exact block_2411
  · exact block_2412
  · exact block_2413
  · exact block_2414

end BFAsymptotic.ExactNode.CachedNode15Sorted
