import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3744 : block 3744 = true := by decide +kernel
private theorem block_3745 : block 3745 = true := by decide +kernel
private theorem block_3746 : block 3746 = true := by decide +kernel
private theorem block_3747 : block 3747 = true := by decide +kernel
private theorem block_3748 : block 3748 = true := by decide +kernel
private theorem block_3749 : block 3749 = true := by decide +kernel
private theorem block_3750 : block 3750 = true := by decide +kernel
private theorem block_3751 : block 3751 = true := by decide +kernel
private theorem block_3752 : block 3752 = true := by decide +kernel

theorem checked_S416 (b : ℕ) (hl : 3744 ≤ b) (hh : b < 3753) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3744 ∨ b = 3745 ∨ b = 3746 ∨ b = 3747 ∨ b = 3748 ∨ b = 3749 ∨ b = 3750 ∨ b = 3751 ∨ b = 3752 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3744
  · exact block_3745
  · exact block_3746
  · exact block_3747
  · exact block_3748
  · exact block_3749
  · exact block_3750
  · exact block_3751
  · exact block_3752

end BFAsymptotic.ExactNode.CachedNode16
