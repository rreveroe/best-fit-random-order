import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_406 : block 406 = true := by decide +kernel
private theorem block_407 : block 407 = true := by decide +kernel
private theorem block_408 : block 408 = true := by decide +kernel
private theorem block_409 : block 409 = true := by decide +kernel
private theorem block_410 : block 410 = true := by decide +kernel
private theorem block_411 : block 411 = true := by decide +kernel
private theorem block_412 : block 412 = true := by decide +kernel

theorem checked_S058 (b : ℕ) (hl : 406 ≤ b) (hh : b < 413) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 406 ∨ b = 407 ∨ b = 408 ∨ b = 409 ∨ b = 410 ∨ b = 411 ∨ b = 412 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_406
  · exact block_407
  · exact block_408
  · exact block_409
  · exact block_410
  · exact block_411
  · exact block_412

end BFAsymptotic.ExactNode.CachedNode15Sorted
