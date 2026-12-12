import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6734 : block 6734 = true := by decide +kernel
private theorem block_6735 : block 6735 = true := by decide +kernel
private theorem block_6736 : block 6736 = true := by decide +kernel
private theorem block_6737 : block 6737 = true := by decide +kernel
private theorem block_6738 : block 6738 = true := by decide +kernel
private theorem block_6739 : block 6739 = true := by decide +kernel
private theorem block_6740 : block 6740 = true := by decide +kernel
private theorem block_6741 : block 6741 = true := by decide +kernel
private theorem block_6742 : block 6742 = true := by decide +kernel
private theorem block_6743 : block 6743 = true := by decide +kernel
private theorem block_6744 : block 6744 = true := by decide +kernel
private theorem block_6745 : block 6745 = true := by decide +kernel
private theorem block_6746 : block 6746 = true := by decide +kernel
private theorem block_6747 : block 6747 = true := by decide +kernel

theorem checked_S481 (b : ℕ) (hl : 6734 ≤ b) (hh : b < 6748) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6734 ∨ b = 6735 ∨ b = 6736 ∨ b = 6737 ∨ b = 6738 ∨ b = 6739 ∨ b = 6740 ∨ b = 6741 ∨ b = 6742 ∨ b = 6743 ∨ b = 6744 ∨ b = 6745 ∨ b = 6746 ∨ b = 6747 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6734
  · exact block_6735
  · exact block_6736
  · exact block_6737
  · exact block_6738
  · exact block_6739
  · exact block_6740
  · exact block_6741
  · exact block_6742
  · exact block_6743
  · exact block_6744
  · exact block_6745
  · exact block_6746
  · exact block_6747

end BFAsymptotic.ExactNode.CachedNode22
