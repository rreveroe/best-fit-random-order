import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3717 : block 3717 = true := by decide +kernel
private theorem block_3718 : block 3718 = true := by decide +kernel
private theorem block_3719 : block 3719 = true := by decide +kernel
private theorem block_3720 : block 3720 = true := by decide +kernel
private theorem block_3721 : block 3721 = true := by decide +kernel
private theorem block_3722 : block 3722 = true := by decide +kernel
private theorem block_3723 : block 3723 = true := by decide +kernel
private theorem block_3724 : block 3724 = true := by decide +kernel
private theorem block_3725 : block 3725 = true := by decide +kernel

theorem checked_S413 (b : ℕ) (hl : 3717 ≤ b) (hh : b < 3726) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3717 ∨ b = 3718 ∨ b = 3719 ∨ b = 3720 ∨ b = 3721 ∨ b = 3722 ∨ b = 3723 ∨ b = 3724 ∨ b = 3725 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3717
  · exact block_3718
  · exact block_3719
  · exact block_3720
  · exact block_3721
  · exact block_3722
  · exact block_3723
  · exact block_3724
  · exact block_3725

end BFAsymptotic.ExactNode.CachedNode16
