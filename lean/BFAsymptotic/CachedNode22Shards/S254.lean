import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3556 : block 3556 = true := by decide +kernel
private theorem block_3557 : block 3557 = true := by decide +kernel
private theorem block_3558 : block 3558 = true := by decide +kernel
private theorem block_3559 : block 3559 = true := by decide +kernel
private theorem block_3560 : block 3560 = true := by decide +kernel
private theorem block_3561 : block 3561 = true := by decide +kernel
private theorem block_3562 : block 3562 = true := by decide +kernel
private theorem block_3563 : block 3563 = true := by decide +kernel
private theorem block_3564 : block 3564 = true := by decide +kernel
private theorem block_3565 : block 3565 = true := by decide +kernel
private theorem block_3566 : block 3566 = true := by decide +kernel
private theorem block_3567 : block 3567 = true := by decide +kernel
private theorem block_3568 : block 3568 = true := by decide +kernel
private theorem block_3569 : block 3569 = true := by decide +kernel

theorem checked_S254 (b : ℕ) (hl : 3556 ≤ b) (hh : b < 3570) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3556 ∨ b = 3557 ∨ b = 3558 ∨ b = 3559 ∨ b = 3560 ∨ b = 3561 ∨ b = 3562 ∨ b = 3563 ∨ b = 3564 ∨ b = 3565 ∨ b = 3566 ∨ b = 3567 ∨ b = 3568 ∨ b = 3569 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3556
  · exact block_3557
  · exact block_3558
  · exact block_3559
  · exact block_3560
  · exact block_3561
  · exact block_3562
  · exact block_3563
  · exact block_3564
  · exact block_3565
  · exact block_3566
  · exact block_3567
  · exact block_3568
  · exact block_3569

end BFAsymptotic.ExactNode.CachedNode22
