import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3584 : block 3584 = true := by decide +kernel
private theorem block_3585 : block 3585 = true := by decide +kernel
private theorem block_3586 : block 3586 = true := by decide +kernel
private theorem block_3587 : block 3587 = true := by decide +kernel
private theorem block_3588 : block 3588 = true := by decide +kernel
private theorem block_3589 : block 3589 = true := by decide +kernel
private theorem block_3590 : block 3590 = true := by decide +kernel
private theorem block_3591 : block 3591 = true := by decide +kernel
private theorem block_3592 : block 3592 = true := by decide +kernel
private theorem block_3593 : block 3593 = true := by decide +kernel
private theorem block_3594 : block 3594 = true := by decide +kernel
private theorem block_3595 : block 3595 = true := by decide +kernel
private theorem block_3596 : block 3596 = true := by decide +kernel
private theorem block_3597 : block 3597 = true := by decide +kernel

theorem checked_S256 (b : ℕ) (hl : 3584 ≤ b) (hh : b < 3598) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3584 ∨ b = 3585 ∨ b = 3586 ∨ b = 3587 ∨ b = 3588 ∨ b = 3589 ∨ b = 3590 ∨ b = 3591 ∨ b = 3592 ∨ b = 3593 ∨ b = 3594 ∨ b = 3595 ∨ b = 3596 ∨ b = 3597 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3584
  · exact block_3585
  · exact block_3586
  · exact block_3587
  · exact block_3588
  · exact block_3589
  · exact block_3590
  · exact block_3591
  · exact block_3592
  · exact block_3593
  · exact block_3594
  · exact block_3595
  · exact block_3596
  · exact block_3597

end BFAsymptotic.ExactNode.CachedNode22
