import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3668 : block 3668 = true := by decide +kernel
private theorem block_3669 : block 3669 = true := by decide +kernel
private theorem block_3670 : block 3670 = true := by decide +kernel
private theorem block_3671 : block 3671 = true := by decide +kernel
private theorem block_3672 : block 3672 = true := by decide +kernel
private theorem block_3673 : block 3673 = true := by decide +kernel
private theorem block_3674 : block 3674 = true := by decide +kernel
private theorem block_3675 : block 3675 = true := by decide +kernel
private theorem block_3676 : block 3676 = true := by decide +kernel
private theorem block_3677 : block 3677 = true := by decide +kernel
private theorem block_3678 : block 3678 = true := by decide +kernel
private theorem block_3679 : block 3679 = true := by decide +kernel
private theorem block_3680 : block 3680 = true := by decide +kernel
private theorem block_3681 : block 3681 = true := by decide +kernel

theorem checked_S262 (b : ℕ) (hl : 3668 ≤ b) (hh : b < 3682) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3668 ∨ b = 3669 ∨ b = 3670 ∨ b = 3671 ∨ b = 3672 ∨ b = 3673 ∨ b = 3674 ∨ b = 3675 ∨ b = 3676 ∨ b = 3677 ∨ b = 3678 ∨ b = 3679 ∨ b = 3680 ∨ b = 3681 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3668
  · exact block_3669
  · exact block_3670
  · exact block_3671
  · exact block_3672
  · exact block_3673
  · exact block_3674
  · exact block_3675
  · exact block_3676
  · exact block_3677
  · exact block_3678
  · exact block_3679
  · exact block_3680
  · exact block_3681

end BFAsymptotic.ExactNode.CachedNode22
