import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3794 : block 3794 = true := by decide +kernel
private theorem block_3795 : block 3795 = true := by decide +kernel
private theorem block_3796 : block 3796 = true := by decide +kernel
private theorem block_3797 : block 3797 = true := by decide +kernel
private theorem block_3798 : block 3798 = true := by decide +kernel
private theorem block_3799 : block 3799 = true := by decide +kernel
private theorem block_3800 : block 3800 = true := by decide +kernel
private theorem block_3801 : block 3801 = true := by decide +kernel
private theorem block_3802 : block 3802 = true := by decide +kernel
private theorem block_3803 : block 3803 = true := by decide +kernel
private theorem block_3804 : block 3804 = true := by decide +kernel
private theorem block_3805 : block 3805 = true := by decide +kernel
private theorem block_3806 : block 3806 = true := by decide +kernel
private theorem block_3807 : block 3807 = true := by decide +kernel

theorem checked_S271 (b : ℕ) (hl : 3794 ≤ b) (hh : b < 3808) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3794 ∨ b = 3795 ∨ b = 3796 ∨ b = 3797 ∨ b = 3798 ∨ b = 3799 ∨ b = 3800 ∨ b = 3801 ∨ b = 3802 ∨ b = 3803 ∨ b = 3804 ∨ b = 3805 ∨ b = 3806 ∨ b = 3807 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3794
  · exact block_3795
  · exact block_3796
  · exact block_3797
  · exact block_3798
  · exact block_3799
  · exact block_3800
  · exact block_3801
  · exact block_3802
  · exact block_3803
  · exact block_3804
  · exact block_3805
  · exact block_3806
  · exact block_3807

end BFAsymptotic.ExactNode.CachedNode22
