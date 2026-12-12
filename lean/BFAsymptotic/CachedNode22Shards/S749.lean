import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10486 : block 10486 = true := by decide +kernel
private theorem block_10487 : block 10487 = true := by decide +kernel
private theorem block_10488 : block 10488 = true := by decide +kernel
private theorem block_10489 : block 10489 = true := by decide +kernel
private theorem block_10490 : block 10490 = true := by decide +kernel
private theorem block_10491 : block 10491 = true := by decide +kernel
private theorem block_10492 : block 10492 = true := by decide +kernel
private theorem block_10493 : block 10493 = true := by decide +kernel
private theorem block_10494 : block 10494 = true := by decide +kernel
private theorem block_10495 : block 10495 = true := by decide +kernel
private theorem block_10496 : block 10496 = true := by decide +kernel
private theorem block_10497 : block 10497 = true := by decide +kernel
private theorem block_10498 : block 10498 = true := by decide +kernel
private theorem block_10499 : block 10499 = true := by decide +kernel

theorem checked_S749 (b : ℕ) (hl : 10486 ≤ b) (hh : b < 10500) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10486 ∨ b = 10487 ∨ b = 10488 ∨ b = 10489 ∨ b = 10490 ∨ b = 10491 ∨ b = 10492 ∨ b = 10493 ∨ b = 10494 ∨ b = 10495 ∨ b = 10496 ∨ b = 10497 ∨ b = 10498 ∨ b = 10499 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10486
  · exact block_10487
  · exact block_10488
  · exact block_10489
  · exact block_10490
  · exact block_10491
  · exact block_10492
  · exact block_10493
  · exact block_10494
  · exact block_10495
  · exact block_10496
  · exact block_10497
  · exact block_10498
  · exact block_10499

end BFAsymptotic.ExactNode.CachedNode22
