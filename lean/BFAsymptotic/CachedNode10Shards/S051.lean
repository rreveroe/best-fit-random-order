import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_408 : block 408 = true := by decide +kernel
private theorem block_409 : block 409 = true := by decide +kernel
private theorem block_410 : block 410 = true := by decide +kernel
private theorem block_411 : block 411 = true := by decide +kernel
private theorem block_412 : block 412 = true := by decide +kernel
private theorem block_413 : block 413 = true := by decide +kernel
private theorem block_414 : block 414 = true := by decide +kernel
private theorem block_415 : block 415 = true := by decide +kernel

theorem checked_S051 (b : ℕ) (hl : 408 ≤ b) (hh : b < 416) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 408 ∨ b = 409 ∨ b = 410 ∨ b = 411 ∨ b = 412 ∨ b = 413 ∨ b = 414 ∨ b = 415 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_408
  · exact block_409
  · exact block_410
  · exact block_411
  · exact block_412
  · exact block_413
  · exact block_414
  · exact block_415

end BFAsymptotic.ExactNode.CachedNode10
