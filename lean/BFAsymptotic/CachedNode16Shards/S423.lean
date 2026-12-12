import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3807 : block 3807 = true := by decide +kernel
private theorem block_3808 : block 3808 = true := by decide +kernel
private theorem block_3809 : block 3809 = true := by decide +kernel
private theorem block_3810 : block 3810 = true := by decide +kernel
private theorem block_3811 : block 3811 = true := by decide +kernel
private theorem block_3812 : block 3812 = true := by decide +kernel
private theorem block_3813 : block 3813 = true := by decide +kernel
private theorem block_3814 : block 3814 = true := by decide +kernel
private theorem block_3815 : block 3815 = true := by decide +kernel

theorem checked_S423 (b : ℕ) (hl : 3807 ≤ b) (hh : b < 3816) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3807 ∨ b = 3808 ∨ b = 3809 ∨ b = 3810 ∨ b = 3811 ∨ b = 3812 ∨ b = 3813 ∨ b = 3814 ∨ b = 3815 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3807
  · exact block_3808
  · exact block_3809
  · exact block_3810
  · exact block_3811
  · exact block_3812
  · exact block_3813
  · exact block_3814
  · exact block_3815

end BFAsymptotic.ExactNode.CachedNode16
