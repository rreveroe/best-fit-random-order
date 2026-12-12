import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3738 : block 3738 = true := by decide +kernel
private theorem block_3739 : block 3739 = true := by decide +kernel
private theorem block_3740 : block 3740 = true := by decide +kernel
private theorem block_3741 : block 3741 = true := by decide +kernel
private theorem block_3742 : block 3742 = true := by decide +kernel
private theorem block_3743 : block 3743 = true := by decide +kernel
private theorem block_3744 : block 3744 = true := by decide +kernel
private theorem block_3745 : block 3745 = true := by decide +kernel
private theorem block_3746 : block 3746 = true := by decide +kernel
private theorem block_3747 : block 3747 = true := by decide +kernel
private theorem block_3748 : block 3748 = true := by decide +kernel
private theorem block_3749 : block 3749 = true := by decide +kernel
private theorem block_3750 : block 3750 = true := by decide +kernel
private theorem block_3751 : block 3751 = true := by decide +kernel

theorem checked_S267 (b : ℕ) (hl : 3738 ≤ b) (hh : b < 3752) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3738 ∨ b = 3739 ∨ b = 3740 ∨ b = 3741 ∨ b = 3742 ∨ b = 3743 ∨ b = 3744 ∨ b = 3745 ∨ b = 3746 ∨ b = 3747 ∨ b = 3748 ∨ b = 3749 ∨ b = 3750 ∨ b = 3751 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3738
  · exact block_3739
  · exact block_3740
  · exact block_3741
  · exact block_3742
  · exact block_3743
  · exact block_3744
  · exact block_3745
  · exact block_3746
  · exact block_3747
  · exact block_3748
  · exact block_3749
  · exact block_3750
  · exact block_3751

end BFAsymptotic.ExactNode.CachedNode22
