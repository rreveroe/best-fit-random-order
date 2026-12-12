import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3710 : block 3710 = true := by decide +kernel
private theorem block_3711 : block 3711 = true := by decide +kernel
private theorem block_3712 : block 3712 = true := by decide +kernel
private theorem block_3713 : block 3713 = true := by decide +kernel
private theorem block_3714 : block 3714 = true := by decide +kernel
private theorem block_3715 : block 3715 = true := by decide +kernel
private theorem block_3716 : block 3716 = true := by decide +kernel
private theorem block_3717 : block 3717 = true := by decide +kernel
private theorem block_3718 : block 3718 = true := by decide +kernel
private theorem block_3719 : block 3719 = true := by decide +kernel
private theorem block_3720 : block 3720 = true := by decide +kernel
private theorem block_3721 : block 3721 = true := by decide +kernel
private theorem block_3722 : block 3722 = true := by decide +kernel
private theorem block_3723 : block 3723 = true := by decide +kernel

theorem checked_S265 (b : ℕ) (hl : 3710 ≤ b) (hh : b < 3724) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3710 ∨ b = 3711 ∨ b = 3712 ∨ b = 3713 ∨ b = 3714 ∨ b = 3715 ∨ b = 3716 ∨ b = 3717 ∨ b = 3718 ∨ b = 3719 ∨ b = 3720 ∨ b = 3721 ∨ b = 3722 ∨ b = 3723 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3710
  · exact block_3711
  · exact block_3712
  · exact block_3713
  · exact block_3714
  · exact block_3715
  · exact block_3716
  · exact block_3717
  · exact block_3718
  · exact block_3719
  · exact block_3720
  · exact block_3721
  · exact block_3722
  · exact block_3723

end BFAsymptotic.ExactNode.CachedNode22
