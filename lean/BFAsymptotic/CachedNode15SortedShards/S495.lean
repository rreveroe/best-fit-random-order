import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3465 : block 3465 = true := by decide +kernel
private theorem block_3466 : block 3466 = true := by decide +kernel
private theorem block_3467 : block 3467 = true := by decide +kernel
private theorem block_3468 : block 3468 = true := by decide +kernel
private theorem block_3469 : block 3469 = true := by decide +kernel
private theorem block_3470 : block 3470 = true := by decide +kernel
private theorem block_3471 : block 3471 = true := by decide +kernel

theorem checked_S495 (b : ℕ) (hl : 3465 ≤ b) (hh : b < 3472) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3465 ∨ b = 3466 ∨ b = 3467 ∨ b = 3468 ∨ b = 3469 ∨ b = 3470 ∨ b = 3471 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3465
  · exact block_3466
  · exact block_3467
  · exact block_3468
  · exact block_3469
  · exact block_3470
  · exact block_3471

end BFAsymptotic.ExactNode.CachedNode15Sorted
