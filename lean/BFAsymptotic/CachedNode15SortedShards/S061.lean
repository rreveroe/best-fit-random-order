import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_427 : block 427 = true := by decide +kernel
private theorem block_428 : block 428 = true := by decide +kernel
private theorem block_429 : block 429 = true := by decide +kernel
private theorem block_430 : block 430 = true := by decide +kernel
private theorem block_431 : block 431 = true := by decide +kernel
private theorem block_432 : block 432 = true := by decide +kernel
private theorem block_433 : block 433 = true := by decide +kernel

theorem checked_S061 (b : ℕ) (hl : 427 ≤ b) (hh : b < 434) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 427 ∨ b = 428 ∨ b = 429 ∨ b = 430 ∨ b = 431 ∨ b = 432 ∨ b = 433 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_427
  · exact block_428
  · exact block_429
  · exact block_430
  · exact block_431
  · exact block_432
  · exact block_433

end BFAsymptotic.ExactNode.CachedNode15Sorted
