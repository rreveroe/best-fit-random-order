import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3808 : block 3808 = true := by decide +kernel
private theorem block_3809 : block 3809 = true := by decide +kernel
private theorem block_3810 : block 3810 = true := by decide +kernel
private theorem block_3811 : block 3811 = true := by decide +kernel
private theorem block_3812 : block 3812 = true := by decide +kernel
private theorem block_3813 : block 3813 = true := by decide +kernel
private theorem block_3814 : block 3814 = true := by decide +kernel
private theorem block_3815 : block 3815 = true := by decide +kernel
private theorem block_3816 : block 3816 = true := by decide +kernel
private theorem block_3817 : block 3817 = true := by decide +kernel
private theorem block_3818 : block 3818 = true := by decide +kernel
private theorem block_3819 : block 3819 = true := by decide +kernel
private theorem block_3820 : block 3820 = true := by decide +kernel
private theorem block_3821 : block 3821 = true := by decide +kernel

theorem checked_S272 (b : ℕ) (hl : 3808 ≤ b) (hh : b < 3822) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3808 ∨ b = 3809 ∨ b = 3810 ∨ b = 3811 ∨ b = 3812 ∨ b = 3813 ∨ b = 3814 ∨ b = 3815 ∨ b = 3816 ∨ b = 3817 ∨ b = 3818 ∨ b = 3819 ∨ b = 3820 ∨ b = 3821 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3808
  · exact block_3809
  · exact block_3810
  · exact block_3811
  · exact block_3812
  · exact block_3813
  · exact block_3814
  · exact block_3815
  · exact block_3816
  · exact block_3817
  · exact block_3818
  · exact block_3819
  · exact block_3820
  · exact block_3821

end BFAsymptotic.ExactNode.CachedNode22
