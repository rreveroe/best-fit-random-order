import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_430 : block 430 = true := by decide +kernel
private theorem block_431 : block 431 = true := by decide +kernel
private theorem block_432 : block 432 = true := by decide +kernel
private theorem block_433 : block 433 = true := by decide +kernel
private theorem block_434 : block 434 = true := by decide +kernel
private theorem block_435 : block 435 = true := by decide +kernel
private theorem block_436 : block 436 = true := by decide +kernel
private theorem block_437 : block 437 = true := by decide +kernel
private theorem block_438 : block 438 = true := by decide +kernel
private theorem block_439 : block 439 = true := by decide +kernel

theorem checked_S043 (b : ℕ) (hl : 430 ≤ b) (hh : b < 440) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 430 ∨ b = 431 ∨ b = 432 ∨ b = 433 ∨ b = 434 ∨ b = 435 ∨ b = 436 ∨ b = 437 ∨ b = 438 ∨ b = 439 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_430
  · exact block_431
  · exact block_432
  · exact block_433
  · exact block_434
  · exact block_435
  · exact block_436
  · exact block_437
  · exact block_438
  · exact block_439

end BFAsymptotic.ExactNode.CachedNode11
