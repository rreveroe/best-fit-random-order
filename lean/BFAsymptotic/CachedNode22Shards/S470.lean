import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6580 : block 6580 = true := by decide +kernel
private theorem block_6581 : block 6581 = true := by decide +kernel
private theorem block_6582 : block 6582 = true := by decide +kernel
private theorem block_6583 : block 6583 = true := by decide +kernel
private theorem block_6584 : block 6584 = true := by decide +kernel
private theorem block_6585 : block 6585 = true := by decide +kernel
private theorem block_6586 : block 6586 = true := by decide +kernel
private theorem block_6587 : block 6587 = true := by decide +kernel
private theorem block_6588 : block 6588 = true := by decide +kernel
private theorem block_6589 : block 6589 = true := by decide +kernel
private theorem block_6590 : block 6590 = true := by decide +kernel
private theorem block_6591 : block 6591 = true := by decide +kernel
private theorem block_6592 : block 6592 = true := by decide +kernel
private theorem block_6593 : block 6593 = true := by decide +kernel

theorem checked_S470 (b : ℕ) (hl : 6580 ≤ b) (hh : b < 6594) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6580 ∨ b = 6581 ∨ b = 6582 ∨ b = 6583 ∨ b = 6584 ∨ b = 6585 ∨ b = 6586 ∨ b = 6587 ∨ b = 6588 ∨ b = 6589 ∨ b = 6590 ∨ b = 6591 ∨ b = 6592 ∨ b = 6593 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6580
  · exact block_6581
  · exact block_6582
  · exact block_6583
  · exact block_6584
  · exact block_6585
  · exact block_6586
  · exact block_6587
  · exact block_6588
  · exact block_6589
  · exact block_6590
  · exact block_6591
  · exact block_6592
  · exact block_6593

end BFAsymptotic.ExactNode.CachedNode22
