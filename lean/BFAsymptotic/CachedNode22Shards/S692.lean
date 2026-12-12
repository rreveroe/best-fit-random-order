import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9688 : block 9688 = true := by decide +kernel
private theorem block_9689 : block 9689 = true := by decide +kernel
private theorem block_9690 : block 9690 = true := by decide +kernel
private theorem block_9691 : block 9691 = true := by decide +kernel
private theorem block_9692 : block 9692 = true := by decide +kernel
private theorem block_9693 : block 9693 = true := by decide +kernel
private theorem block_9694 : block 9694 = true := by decide +kernel
private theorem block_9695 : block 9695 = true := by decide +kernel
private theorem block_9696 : block 9696 = true := by decide +kernel
private theorem block_9697 : block 9697 = true := by decide +kernel
private theorem block_9698 : block 9698 = true := by decide +kernel
private theorem block_9699 : block 9699 = true := by decide +kernel
private theorem block_9700 : block 9700 = true := by decide +kernel
private theorem block_9701 : block 9701 = true := by decide +kernel

theorem checked_S692 (b : ℕ) (hl : 9688 ≤ b) (hh : b < 9702) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9688 ∨ b = 9689 ∨ b = 9690 ∨ b = 9691 ∨ b = 9692 ∨ b = 9693 ∨ b = 9694 ∨ b = 9695 ∨ b = 9696 ∨ b = 9697 ∨ b = 9698 ∨ b = 9699 ∨ b = 9700 ∨ b = 9701 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9688
  · exact block_9689
  · exact block_9690
  · exact block_9691
  · exact block_9692
  · exact block_9693
  · exact block_9694
  · exact block_9695
  · exact block_9696
  · exact block_9697
  · exact block_9698
  · exact block_9699
  · exact block_9700
  · exact block_9701

end BFAsymptotic.ExactNode.CachedNode22
