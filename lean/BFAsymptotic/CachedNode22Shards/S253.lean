import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3542 : block 3542 = true := by decide +kernel
private theorem block_3543 : block 3543 = true := by decide +kernel
private theorem block_3544 : block 3544 = true := by decide +kernel
private theorem block_3545 : block 3545 = true := by decide +kernel
private theorem block_3546 : block 3546 = true := by decide +kernel
private theorem block_3547 : block 3547 = true := by decide +kernel
private theorem block_3548 : block 3548 = true := by decide +kernel
private theorem block_3549 : block 3549 = true := by decide +kernel
private theorem block_3550 : block 3550 = true := by decide +kernel
private theorem block_3551 : block 3551 = true := by decide +kernel
private theorem block_3552 : block 3552 = true := by decide +kernel
private theorem block_3553 : block 3553 = true := by decide +kernel
private theorem block_3554 : block 3554 = true := by decide +kernel
private theorem block_3555 : block 3555 = true := by decide +kernel

theorem checked_S253 (b : ℕ) (hl : 3542 ≤ b) (hh : b < 3556) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3542 ∨ b = 3543 ∨ b = 3544 ∨ b = 3545 ∨ b = 3546 ∨ b = 3547 ∨ b = 3548 ∨ b = 3549 ∨ b = 3550 ∨ b = 3551 ∨ b = 3552 ∨ b = 3553 ∨ b = 3554 ∨ b = 3555 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3542
  · exact block_3543
  · exact block_3544
  · exact block_3545
  · exact block_3546
  · exact block_3547
  · exact block_3548
  · exact block_3549
  · exact block_3550
  · exact block_3551
  · exact block_3552
  · exact block_3553
  · exact block_3554
  · exact block_3555

end BFAsymptotic.ExactNode.CachedNode22
