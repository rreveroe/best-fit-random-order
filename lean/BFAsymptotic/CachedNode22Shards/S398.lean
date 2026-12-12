import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5572 : block 5572 = true := by decide +kernel
private theorem block_5573 : block 5573 = true := by decide +kernel
private theorem block_5574 : block 5574 = true := by decide +kernel
private theorem block_5575 : block 5575 = true := by decide +kernel
private theorem block_5576 : block 5576 = true := by decide +kernel
private theorem block_5577 : block 5577 = true := by decide +kernel
private theorem block_5578 : block 5578 = true := by decide +kernel
private theorem block_5579 : block 5579 = true := by decide +kernel
private theorem block_5580 : block 5580 = true := by decide +kernel
private theorem block_5581 : block 5581 = true := by decide +kernel
private theorem block_5582 : block 5582 = true := by decide +kernel
private theorem block_5583 : block 5583 = true := by decide +kernel
private theorem block_5584 : block 5584 = true := by decide +kernel
private theorem block_5585 : block 5585 = true := by decide +kernel

theorem checked_S398 (b : ℕ) (hl : 5572 ≤ b) (hh : b < 5586) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5572 ∨ b = 5573 ∨ b = 5574 ∨ b = 5575 ∨ b = 5576 ∨ b = 5577 ∨ b = 5578 ∨ b = 5579 ∨ b = 5580 ∨ b = 5581 ∨ b = 5582 ∨ b = 5583 ∨ b = 5584 ∨ b = 5585 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5572
  · exact block_5573
  · exact block_5574
  · exact block_5575
  · exact block_5576
  · exact block_5577
  · exact block_5578
  · exact block_5579
  · exact block_5580
  · exact block_5581
  · exact block_5582
  · exact block_5583
  · exact block_5584
  · exact block_5585

end BFAsymptotic.ExactNode.CachedNode22
