import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3798 : block 3798 = true := by decide +kernel
private theorem block_3799 : block 3799 = true := by decide +kernel
private theorem block_3800 : block 3800 = true := by decide +kernel
private theorem block_3801 : block 3801 = true := by decide +kernel
private theorem block_3802 : block 3802 = true := by decide +kernel
private theorem block_3803 : block 3803 = true := by decide +kernel
private theorem block_3804 : block 3804 = true := by decide +kernel
private theorem block_3805 : block 3805 = true := by decide +kernel
private theorem block_3806 : block 3806 = true := by decide +kernel

theorem checked_S422 (b : ℕ) (hl : 3798 ≤ b) (hh : b < 3807) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3798 ∨ b = 3799 ∨ b = 3800 ∨ b = 3801 ∨ b = 3802 ∨ b = 3803 ∨ b = 3804 ∨ b = 3805 ∨ b = 3806 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3798
  · exact block_3799
  · exact block_3800
  · exact block_3801
  · exact block_3802
  · exact block_3803
  · exact block_3804
  · exact block_3805
  · exact block_3806

end BFAsymptotic.ExactNode.CachedNode16
