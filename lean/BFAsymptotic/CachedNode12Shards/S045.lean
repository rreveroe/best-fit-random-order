import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_450 : block 450 = true := by decide +kernel
private theorem block_451 : block 451 = true := by decide +kernel
private theorem block_452 : block 452 = true := by decide +kernel
private theorem block_453 : block 453 = true := by decide +kernel
private theorem block_454 : block 454 = true := by decide +kernel
private theorem block_455 : block 455 = true := by decide +kernel
private theorem block_456 : block 456 = true := by decide +kernel
private theorem block_457 : block 457 = true := by decide +kernel
private theorem block_458 : block 458 = true := by decide +kernel
private theorem block_459 : block 459 = true := by decide +kernel

theorem checked_S045 (b : ℕ) (hl : 450 ≤ b) (hh : b < 460) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 450 ∨ b = 451 ∨ b = 452 ∨ b = 453 ∨ b = 454 ∨ b = 455 ∨ b = 456 ∨ b = 457 ∨ b = 458 ∨ b = 459 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_450
  · exact block_451
  · exact block_452
  · exact block_453
  · exact block_454
  · exact block_455
  · exact block_456
  · exact block_457
  · exact block_458
  · exact block_459

end BFAsymptotic.ExactNode.CachedNode12
