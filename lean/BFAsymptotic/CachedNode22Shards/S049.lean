import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_686 : block 686 = true := by decide +kernel
private theorem block_687 : block 687 = true := by decide +kernel
private theorem block_688 : block 688 = true := by decide +kernel
private theorem block_689 : block 689 = true := by decide +kernel
private theorem block_690 : block 690 = true := by decide +kernel
private theorem block_691 : block 691 = true := by decide +kernel
private theorem block_692 : block 692 = true := by decide +kernel
private theorem block_693 : block 693 = true := by decide +kernel
private theorem block_694 : block 694 = true := by decide +kernel
private theorem block_695 : block 695 = true := by decide +kernel
private theorem block_696 : block 696 = true := by decide +kernel
private theorem block_697 : block 697 = true := by decide +kernel
private theorem block_698 : block 698 = true := by decide +kernel
private theorem block_699 : block 699 = true := by decide +kernel

theorem checked_S049 (b : ℕ) (hl : 686 ≤ b) (hh : b < 700) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 686 ∨ b = 687 ∨ b = 688 ∨ b = 689 ∨ b = 690 ∨ b = 691 ∨ b = 692 ∨ b = 693 ∨ b = 694 ∨ b = 695 ∨ b = 696 ∨ b = 697 ∨ b = 698 ∨ b = 699 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_686
  · exact block_687
  · exact block_688
  · exact block_689
  · exact block_690
  · exact block_691
  · exact block_692
  · exact block_693
  · exact block_694
  · exact block_695
  · exact block_696
  · exact block_697
  · exact block_698
  · exact block_699

end BFAsymptotic.ExactNode.CachedNode22
