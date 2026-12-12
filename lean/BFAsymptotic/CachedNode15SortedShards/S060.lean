import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_420 : block 420 = true := by decide +kernel
private theorem block_421 : block 421 = true := by decide +kernel
private theorem block_422 : block 422 = true := by decide +kernel
private theorem block_423 : block 423 = true := by decide +kernel
private theorem block_424 : block 424 = true := by decide +kernel
private theorem block_425 : block 425 = true := by decide +kernel
private theorem block_426 : block 426 = true := by decide +kernel

theorem checked_S060 (b : ℕ) (hl : 420 ≤ b) (hh : b < 427) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 420 ∨ b = 421 ∨ b = 422 ∨ b = 423 ∨ b = 424 ∨ b = 425 ∨ b = 426 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_420
  · exact block_421
  · exact block_422
  · exact block_423
  · exact block_424
  · exact block_425
  · exact block_426

end BFAsymptotic.ExactNode.CachedNode15Sorted
