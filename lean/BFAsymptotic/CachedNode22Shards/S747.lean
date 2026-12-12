import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10458 : block 10458 = true := by decide +kernel
private theorem block_10459 : block 10459 = true := by decide +kernel
private theorem block_10460 : block 10460 = true := by decide +kernel
private theorem block_10461 : block 10461 = true := by decide +kernel
private theorem block_10462 : block 10462 = true := by decide +kernel
private theorem block_10463 : block 10463 = true := by decide +kernel
private theorem block_10464 : block 10464 = true := by decide +kernel
private theorem block_10465 : block 10465 = true := by decide +kernel
private theorem block_10466 : block 10466 = true := by decide +kernel
private theorem block_10467 : block 10467 = true := by decide +kernel
private theorem block_10468 : block 10468 = true := by decide +kernel
private theorem block_10469 : block 10469 = true := by decide +kernel
private theorem block_10470 : block 10470 = true := by decide +kernel
private theorem block_10471 : block 10471 = true := by decide +kernel

theorem checked_S747 (b : ℕ) (hl : 10458 ≤ b) (hh : b < 10472) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10458 ∨ b = 10459 ∨ b = 10460 ∨ b = 10461 ∨ b = 10462 ∨ b = 10463 ∨ b = 10464 ∨ b = 10465 ∨ b = 10466 ∨ b = 10467 ∨ b = 10468 ∨ b = 10469 ∨ b = 10470 ∨ b = 10471 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10458
  · exact block_10459
  · exact block_10460
  · exact block_10461
  · exact block_10462
  · exact block_10463
  · exact block_10464
  · exact block_10465
  · exact block_10466
  · exact block_10467
  · exact block_10468
  · exact block_10469
  · exact block_10470
  · exact block_10471

end BFAsymptotic.ExactNode.CachedNode22
