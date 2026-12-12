import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3816 : block 3816 = true := by decide +kernel
private theorem block_3817 : block 3817 = true := by decide +kernel
private theorem block_3818 : block 3818 = true := by decide +kernel
private theorem block_3819 : block 3819 = true := by decide +kernel
private theorem block_3820 : block 3820 = true := by decide +kernel
private theorem block_3821 : block 3821 = true := by decide +kernel
private theorem block_3822 : block 3822 = true := by decide +kernel
private theorem block_3823 : block 3823 = true := by decide +kernel
private theorem block_3824 : block 3824 = true := by decide +kernel

theorem checked_S424 (b : ℕ) (hl : 3816 ≤ b) (hh : b < 3825) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3816 ∨ b = 3817 ∨ b = 3818 ∨ b = 3819 ∨ b = 3820 ∨ b = 3821 ∨ b = 3822 ∨ b = 3823 ∨ b = 3824 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3816
  · exact block_3817
  · exact block_3818
  · exact block_3819
  · exact block_3820
  · exact block_3821
  · exact block_3822
  · exact block_3823
  · exact block_3824

end BFAsymptotic.ExactNode.CachedNode16
