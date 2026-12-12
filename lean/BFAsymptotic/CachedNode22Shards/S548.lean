import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7672 : block 7672 = true := by decide +kernel
private theorem block_7673 : block 7673 = true := by decide +kernel
private theorem block_7674 : block 7674 = true := by decide +kernel
private theorem block_7675 : block 7675 = true := by decide +kernel
private theorem block_7676 : block 7676 = true := by decide +kernel
private theorem block_7677 : block 7677 = true := by decide +kernel
private theorem block_7678 : block 7678 = true := by decide +kernel
private theorem block_7679 : block 7679 = true := by decide +kernel
private theorem block_7680 : block 7680 = true := by decide +kernel
private theorem block_7681 : block 7681 = true := by decide +kernel
private theorem block_7682 : block 7682 = true := by decide +kernel
private theorem block_7683 : block 7683 = true := by decide +kernel
private theorem block_7684 : block 7684 = true := by decide +kernel
private theorem block_7685 : block 7685 = true := by decide +kernel

theorem checked_S548 (b : ℕ) (hl : 7672 ≤ b) (hh : b < 7686) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7672 ∨ b = 7673 ∨ b = 7674 ∨ b = 7675 ∨ b = 7676 ∨ b = 7677 ∨ b = 7678 ∨ b = 7679 ∨ b = 7680 ∨ b = 7681 ∨ b = 7682 ∨ b = 7683 ∨ b = 7684 ∨ b = 7685 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7672
  · exact block_7673
  · exact block_7674
  · exact block_7675
  · exact block_7676
  · exact block_7677
  · exact block_7678
  · exact block_7679
  · exact block_7680
  · exact block_7681
  · exact block_7682
  · exact block_7683
  · exact block_7684
  · exact block_7685

end BFAsymptotic.ExactNode.CachedNode22
