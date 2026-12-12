import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3752 : block 3752 = true := by decide +kernel
private theorem block_3753 : block 3753 = true := by decide +kernel
private theorem block_3754 : block 3754 = true := by decide +kernel
private theorem block_3755 : block 3755 = true := by decide +kernel
private theorem block_3756 : block 3756 = true := by decide +kernel
private theorem block_3757 : block 3757 = true := by decide +kernel
private theorem block_3758 : block 3758 = true := by decide +kernel
private theorem block_3759 : block 3759 = true := by decide +kernel
private theorem block_3760 : block 3760 = true := by decide +kernel
private theorem block_3761 : block 3761 = true := by decide +kernel
private theorem block_3762 : block 3762 = true := by decide +kernel
private theorem block_3763 : block 3763 = true := by decide +kernel
private theorem block_3764 : block 3764 = true := by decide +kernel
private theorem block_3765 : block 3765 = true := by decide +kernel

theorem checked_S268 (b : ℕ) (hl : 3752 ≤ b) (hh : b < 3766) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3752 ∨ b = 3753 ∨ b = 3754 ∨ b = 3755 ∨ b = 3756 ∨ b = 3757 ∨ b = 3758 ∨ b = 3759 ∨ b = 3760 ∨ b = 3761 ∨ b = 3762 ∨ b = 3763 ∨ b = 3764 ∨ b = 3765 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3752
  · exact block_3753
  · exact block_3754
  · exact block_3755
  · exact block_3756
  · exact block_3757
  · exact block_3758
  · exact block_3759
  · exact block_3760
  · exact block_3761
  · exact block_3762
  · exact block_3763
  · exact block_3764
  · exact block_3765

end BFAsymptotic.ExactNode.CachedNode22
