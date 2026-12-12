import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3780 : block 3780 = true := by decide +kernel
private theorem block_3781 : block 3781 = true := by decide +kernel
private theorem block_3782 : block 3782 = true := by decide +kernel
private theorem block_3783 : block 3783 = true := by decide +kernel
private theorem block_3784 : block 3784 = true := by decide +kernel
private theorem block_3785 : block 3785 = true := by decide +kernel
private theorem block_3786 : block 3786 = true := by decide +kernel
private theorem block_3787 : block 3787 = true := by decide +kernel
private theorem block_3788 : block 3788 = true := by decide +kernel
private theorem block_3789 : block 3789 = true := by decide +kernel
private theorem block_3790 : block 3790 = true := by decide +kernel
private theorem block_3791 : block 3791 = true := by decide +kernel
private theorem block_3792 : block 3792 = true := by decide +kernel
private theorem block_3793 : block 3793 = true := by decide +kernel

theorem checked_S270 (b : ℕ) (hl : 3780 ≤ b) (hh : b < 3794) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3780 ∨ b = 3781 ∨ b = 3782 ∨ b = 3783 ∨ b = 3784 ∨ b = 3785 ∨ b = 3786 ∨ b = 3787 ∨ b = 3788 ∨ b = 3789 ∨ b = 3790 ∨ b = 3791 ∨ b = 3792 ∨ b = 3793 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3780
  · exact block_3781
  · exact block_3782
  · exact block_3783
  · exact block_3784
  · exact block_3785
  · exact block_3786
  · exact block_3787
  · exact block_3788
  · exact block_3789
  · exact block_3790
  · exact block_3791
  · exact block_3792
  · exact block_3793

end BFAsymptotic.ExactNode.CachedNode22
