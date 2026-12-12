import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3753 : block 3753 = true := by decide +kernel
private theorem block_3754 : block 3754 = true := by decide +kernel
private theorem block_3755 : block 3755 = true := by decide +kernel
private theorem block_3756 : block 3756 = true := by decide +kernel
private theorem block_3757 : block 3757 = true := by decide +kernel
private theorem block_3758 : block 3758 = true := by decide +kernel
private theorem block_3759 : block 3759 = true := by decide +kernel
private theorem block_3760 : block 3760 = true := by decide +kernel
private theorem block_3761 : block 3761 = true := by decide +kernel

theorem checked_S417 (b : ℕ) (hl : 3753 ≤ b) (hh : b < 3762) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3753 ∨ b = 3754 ∨ b = 3755 ∨ b = 3756 ∨ b = 3757 ∨ b = 3758 ∨ b = 3759 ∨ b = 3760 ∨ b = 3761 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3753
  · exact block_3754
  · exact block_3755
  · exact block_3756
  · exact block_3757
  · exact block_3758
  · exact block_3759
  · exact block_3760
  · exact block_3761

end BFAsymptotic.ExactNode.CachedNode16
