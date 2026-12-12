import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_462 : block 462 = true := by decide +kernel
private theorem block_463 : block 463 = true := by decide +kernel
private theorem block_464 : block 464 = true := by decide +kernel
private theorem block_465 : block 465 = true := by decide +kernel
private theorem block_466 : block 466 = true := by decide +kernel
private theorem block_467 : block 467 = true := by decide +kernel
private theorem block_468 : block 468 = true := by decide +kernel

theorem checked_S066 (b : ℕ) (hl : 462 ≤ b) (hh : b < 469) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 462 ∨ b = 463 ∨ b = 464 ∨ b = 465 ∨ b = 466 ∨ b = 467 ∨ b = 468 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_462
  · exact block_463
  · exact block_464
  · exact block_465
  · exact block_466
  · exact block_467
  · exact block_468

end BFAsymptotic.ExactNode.CachedNode15Sorted
