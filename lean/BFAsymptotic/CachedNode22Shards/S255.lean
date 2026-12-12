import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3570 : block 3570 = true := by decide +kernel
private theorem block_3571 : block 3571 = true := by decide +kernel
private theorem block_3572 : block 3572 = true := by decide +kernel
private theorem block_3573 : block 3573 = true := by decide +kernel
private theorem block_3574 : block 3574 = true := by decide +kernel
private theorem block_3575 : block 3575 = true := by decide +kernel
private theorem block_3576 : block 3576 = true := by decide +kernel
private theorem block_3577 : block 3577 = true := by decide +kernel
private theorem block_3578 : block 3578 = true := by decide +kernel
private theorem block_3579 : block 3579 = true := by decide +kernel
private theorem block_3580 : block 3580 = true := by decide +kernel
private theorem block_3581 : block 3581 = true := by decide +kernel
private theorem block_3582 : block 3582 = true := by decide +kernel
private theorem block_3583 : block 3583 = true := by decide +kernel

theorem checked_S255 (b : ℕ) (hl : 3570 ≤ b) (hh : b < 3584) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3570 ∨ b = 3571 ∨ b = 3572 ∨ b = 3573 ∨ b = 3574 ∨ b = 3575 ∨ b = 3576 ∨ b = 3577 ∨ b = 3578 ∨ b = 3579 ∨ b = 3580 ∨ b = 3581 ∨ b = 3582 ∨ b = 3583 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3570
  · exact block_3571
  · exact block_3572
  · exact block_3573
  · exact block_3574
  · exact block_3575
  · exact block_3576
  · exact block_3577
  · exact block_3578
  · exact block_3579
  · exact block_3580
  · exact block_3581
  · exact block_3582
  · exact block_3583

end BFAsymptotic.ExactNode.CachedNode22
