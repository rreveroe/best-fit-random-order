import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3766 : block 3766 = true := by decide +kernel
private theorem block_3767 : block 3767 = true := by decide +kernel
private theorem block_3768 : block 3768 = true := by decide +kernel
private theorem block_3769 : block 3769 = true := by decide +kernel
private theorem block_3770 : block 3770 = true := by decide +kernel
private theorem block_3771 : block 3771 = true := by decide +kernel
private theorem block_3772 : block 3772 = true := by decide +kernel
private theorem block_3773 : block 3773 = true := by decide +kernel
private theorem block_3774 : block 3774 = true := by decide +kernel
private theorem block_3775 : block 3775 = true := by decide +kernel
private theorem block_3776 : block 3776 = true := by decide +kernel
private theorem block_3777 : block 3777 = true := by decide +kernel
private theorem block_3778 : block 3778 = true := by decide +kernel
private theorem block_3779 : block 3779 = true := by decide +kernel

theorem checked_S269 (b : ℕ) (hl : 3766 ≤ b) (hh : b < 3780) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3766 ∨ b = 3767 ∨ b = 3768 ∨ b = 3769 ∨ b = 3770 ∨ b = 3771 ∨ b = 3772 ∨ b = 3773 ∨ b = 3774 ∨ b = 3775 ∨ b = 3776 ∨ b = 3777 ∨ b = 3778 ∨ b = 3779 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3766
  · exact block_3767
  · exact block_3768
  · exact block_3769
  · exact block_3770
  · exact block_3771
  · exact block_3772
  · exact block_3773
  · exact block_3774
  · exact block_3775
  · exact block_3776
  · exact block_3777
  · exact block_3778
  · exact block_3779

end BFAsymptotic.ExactNode.CachedNode22
