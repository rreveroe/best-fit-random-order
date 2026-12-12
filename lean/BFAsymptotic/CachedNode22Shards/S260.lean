import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3640 : block 3640 = true := by decide +kernel
private theorem block_3641 : block 3641 = true := by decide +kernel
private theorem block_3642 : block 3642 = true := by decide +kernel
private theorem block_3643 : block 3643 = true := by decide +kernel
private theorem block_3644 : block 3644 = true := by decide +kernel
private theorem block_3645 : block 3645 = true := by decide +kernel
private theorem block_3646 : block 3646 = true := by decide +kernel
private theorem block_3647 : block 3647 = true := by decide +kernel
private theorem block_3648 : block 3648 = true := by decide +kernel
private theorem block_3649 : block 3649 = true := by decide +kernel
private theorem block_3650 : block 3650 = true := by decide +kernel
private theorem block_3651 : block 3651 = true := by decide +kernel
private theorem block_3652 : block 3652 = true := by decide +kernel
private theorem block_3653 : block 3653 = true := by decide +kernel

theorem checked_S260 (b : ℕ) (hl : 3640 ≤ b) (hh : b < 3654) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3640 ∨ b = 3641 ∨ b = 3642 ∨ b = 3643 ∨ b = 3644 ∨ b = 3645 ∨ b = 3646 ∨ b = 3647 ∨ b = 3648 ∨ b = 3649 ∨ b = 3650 ∨ b = 3651 ∨ b = 3652 ∨ b = 3653 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3640
  · exact block_3641
  · exact block_3642
  · exact block_3643
  · exact block_3644
  · exact block_3645
  · exact block_3646
  · exact block_3647
  · exact block_3648
  · exact block_3649
  · exact block_3650
  · exact block_3651
  · exact block_3652
  · exact block_3653

end BFAsymptotic.ExactNode.CachedNode22
