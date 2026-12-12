import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3654 : block 3654 = true := by decide +kernel
private theorem block_3655 : block 3655 = true := by decide +kernel
private theorem block_3656 : block 3656 = true := by decide +kernel
private theorem block_3657 : block 3657 = true := by decide +kernel
private theorem block_3658 : block 3658 = true := by decide +kernel
private theorem block_3659 : block 3659 = true := by decide +kernel
private theorem block_3660 : block 3660 = true := by decide +kernel
private theorem block_3661 : block 3661 = true := by decide +kernel
private theorem block_3662 : block 3662 = true := by decide +kernel
private theorem block_3663 : block 3663 = true := by decide +kernel
private theorem block_3664 : block 3664 = true := by decide +kernel
private theorem block_3665 : block 3665 = true := by decide +kernel
private theorem block_3666 : block 3666 = true := by decide +kernel
private theorem block_3667 : block 3667 = true := by decide +kernel

theorem checked_S261 (b : ℕ) (hl : 3654 ≤ b) (hh : b < 3668) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3654 ∨ b = 3655 ∨ b = 3656 ∨ b = 3657 ∨ b = 3658 ∨ b = 3659 ∨ b = 3660 ∨ b = 3661 ∨ b = 3662 ∨ b = 3663 ∨ b = 3664 ∨ b = 3665 ∨ b = 3666 ∨ b = 3667 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3654
  · exact block_3655
  · exact block_3656
  · exact block_3657
  · exact block_3658
  · exact block_3659
  · exact block_3660
  · exact block_3661
  · exact block_3662
  · exact block_3663
  · exact block_3664
  · exact block_3665
  · exact block_3666
  · exact block_3667

end BFAsymptotic.ExactNode.CachedNode22
