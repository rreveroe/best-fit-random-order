import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3789 : block 3789 = true := by decide +kernel
private theorem block_3790 : block 3790 = true := by decide +kernel
private theorem block_3791 : block 3791 = true := by decide +kernel
private theorem block_3792 : block 3792 = true := by decide +kernel
private theorem block_3793 : block 3793 = true := by decide +kernel
private theorem block_3794 : block 3794 = true := by decide +kernel
private theorem block_3795 : block 3795 = true := by decide +kernel
private theorem block_3796 : block 3796 = true := by decide +kernel
private theorem block_3797 : block 3797 = true := by decide +kernel

theorem checked_S421 (b : ℕ) (hl : 3789 ≤ b) (hh : b < 3798) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3789 ∨ b = 3790 ∨ b = 3791 ∨ b = 3792 ∨ b = 3793 ∨ b = 3794 ∨ b = 3795 ∨ b = 3796 ∨ b = 3797 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3789
  · exact block_3790
  · exact block_3791
  · exact block_3792
  · exact block_3793
  · exact block_3794
  · exact block_3795
  · exact block_3796
  · exact block_3797

end BFAsymptotic.ExactNode.CachedNode16
