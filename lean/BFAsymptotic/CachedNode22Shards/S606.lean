import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8484 : block 8484 = true := by decide +kernel
private theorem block_8485 : block 8485 = true := by decide +kernel
private theorem block_8486 : block 8486 = true := by decide +kernel
private theorem block_8487 : block 8487 = true := by decide +kernel
private theorem block_8488 : block 8488 = true := by decide +kernel
private theorem block_8489 : block 8489 = true := by decide +kernel
private theorem block_8490 : block 8490 = true := by decide +kernel
private theorem block_8491 : block 8491 = true := by decide +kernel
private theorem block_8492 : block 8492 = true := by decide +kernel
private theorem block_8493 : block 8493 = true := by decide +kernel
private theorem block_8494 : block 8494 = true := by decide +kernel
private theorem block_8495 : block 8495 = true := by decide +kernel
private theorem block_8496 : block 8496 = true := by decide +kernel
private theorem block_8497 : block 8497 = true := by decide +kernel

theorem checked_S606 (b : ℕ) (hl : 8484 ≤ b) (hh : b < 8498) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8484 ∨ b = 8485 ∨ b = 8486 ∨ b = 8487 ∨ b = 8488 ∨ b = 8489 ∨ b = 8490 ∨ b = 8491 ∨ b = 8492 ∨ b = 8493 ∨ b = 8494 ∨ b = 8495 ∨ b = 8496 ∨ b = 8497 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8484
  · exact block_8485
  · exact block_8486
  · exact block_8487
  · exact block_8488
  · exact block_8489
  · exact block_8490
  · exact block_8491
  · exact block_8492
  · exact block_8493
  · exact block_8494
  · exact block_8495
  · exact block_8496
  · exact block_8497

end BFAsymptotic.ExactNode.CachedNode22
