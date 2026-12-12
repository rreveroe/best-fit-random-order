import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3822 : block 3822 = true := by decide +kernel
private theorem block_3823 : block 3823 = true := by decide +kernel
private theorem block_3824 : block 3824 = true := by decide +kernel
private theorem block_3825 : block 3825 = true := by decide +kernel
private theorem block_3826 : block 3826 = true := by decide +kernel
private theorem block_3827 : block 3827 = true := by decide +kernel
private theorem block_3828 : block 3828 = true := by decide +kernel
private theorem block_3829 : block 3829 = true := by decide +kernel
private theorem block_3830 : block 3830 = true := by decide +kernel
private theorem block_3831 : block 3831 = true := by decide +kernel
private theorem block_3832 : block 3832 = true := by decide +kernel
private theorem block_3833 : block 3833 = true := by decide +kernel
private theorem block_3834 : block 3834 = true := by decide +kernel
private theorem block_3835 : block 3835 = true := by decide +kernel

theorem checked_S273 (b : ℕ) (hl : 3822 ≤ b) (hh : b < 3836) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3822 ∨ b = 3823 ∨ b = 3824 ∨ b = 3825 ∨ b = 3826 ∨ b = 3827 ∨ b = 3828 ∨ b = 3829 ∨ b = 3830 ∨ b = 3831 ∨ b = 3832 ∨ b = 3833 ∨ b = 3834 ∨ b = 3835 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3822
  · exact block_3823
  · exact block_3824
  · exact block_3825
  · exact block_3826
  · exact block_3827
  · exact block_3828
  · exact block_3829
  · exact block_3830
  · exact block_3831
  · exact block_3832
  · exact block_3833
  · exact block_3834
  · exact block_3835

end BFAsymptotic.ExactNode.CachedNode22
