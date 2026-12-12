import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10472 : block 10472 = true := by decide +kernel
private theorem block_10473 : block 10473 = true := by decide +kernel
private theorem block_10474 : block 10474 = true := by decide +kernel
private theorem block_10475 : block 10475 = true := by decide +kernel
private theorem block_10476 : block 10476 = true := by decide +kernel
private theorem block_10477 : block 10477 = true := by decide +kernel
private theorem block_10478 : block 10478 = true := by decide +kernel
private theorem block_10479 : block 10479 = true := by decide +kernel
private theorem block_10480 : block 10480 = true := by decide +kernel
private theorem block_10481 : block 10481 = true := by decide +kernel
private theorem block_10482 : block 10482 = true := by decide +kernel
private theorem block_10483 : block 10483 = true := by decide +kernel
private theorem block_10484 : block 10484 = true := by decide +kernel
private theorem block_10485 : block 10485 = true := by decide +kernel

theorem checked_S748 (b : ℕ) (hl : 10472 ≤ b) (hh : b < 10486) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10472 ∨ b = 10473 ∨ b = 10474 ∨ b = 10475 ∨ b = 10476 ∨ b = 10477 ∨ b = 10478 ∨ b = 10479 ∨ b = 10480 ∨ b = 10481 ∨ b = 10482 ∨ b = 10483 ∨ b = 10484 ∨ b = 10485 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10472
  · exact block_10473
  · exact block_10474
  · exact block_10475
  · exact block_10476
  · exact block_10477
  · exact block_10478
  · exact block_10479
  · exact block_10480
  · exact block_10481
  · exact block_10482
  · exact block_10483
  · exact block_10484
  · exact block_10485

end BFAsymptotic.ExactNode.CachedNode22
