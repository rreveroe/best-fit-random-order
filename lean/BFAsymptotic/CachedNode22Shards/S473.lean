import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6622 : block 6622 = true := by decide +kernel
private theorem block_6623 : block 6623 = true := by decide +kernel
private theorem block_6624 : block 6624 = true := by decide +kernel
private theorem block_6625 : block 6625 = true := by decide +kernel
private theorem block_6626 : block 6626 = true := by decide +kernel
private theorem block_6627 : block 6627 = true := by decide +kernel
private theorem block_6628 : block 6628 = true := by decide +kernel
private theorem block_6629 : block 6629 = true := by decide +kernel
private theorem block_6630 : block 6630 = true := by decide +kernel
private theorem block_6631 : block 6631 = true := by decide +kernel
private theorem block_6632 : block 6632 = true := by decide +kernel
private theorem block_6633 : block 6633 = true := by decide +kernel
private theorem block_6634 : block 6634 = true := by decide +kernel
private theorem block_6635 : block 6635 = true := by decide +kernel

theorem checked_S473 (b : ℕ) (hl : 6622 ≤ b) (hh : b < 6636) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6622 ∨ b = 6623 ∨ b = 6624 ∨ b = 6625 ∨ b = 6626 ∨ b = 6627 ∨ b = 6628 ∨ b = 6629 ∨ b = 6630 ∨ b = 6631 ∨ b = 6632 ∨ b = 6633 ∨ b = 6634 ∨ b = 6635 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6622
  · exact block_6623
  · exact block_6624
  · exact block_6625
  · exact block_6626
  · exact block_6627
  · exact block_6628
  · exact block_6629
  · exact block_6630
  · exact block_6631
  · exact block_6632
  · exact block_6633
  · exact block_6634
  · exact block_6635

end BFAsymptotic.ExactNode.CachedNode22
