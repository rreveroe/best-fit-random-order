import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8666 : block 8666 = true := by decide +kernel
private theorem block_8667 : block 8667 = true := by decide +kernel
private theorem block_8668 : block 8668 = true := by decide +kernel
private theorem block_8669 : block 8669 = true := by decide +kernel
private theorem block_8670 : block 8670 = true := by decide +kernel
private theorem block_8671 : block 8671 = true := by decide +kernel
private theorem block_8672 : block 8672 = true := by decide +kernel
private theorem block_8673 : block 8673 = true := by decide +kernel
private theorem block_8674 : block 8674 = true := by decide +kernel
private theorem block_8675 : block 8675 = true := by decide +kernel
private theorem block_8676 : block 8676 = true := by decide +kernel
private theorem block_8677 : block 8677 = true := by decide +kernel
private theorem block_8678 : block 8678 = true := by decide +kernel
private theorem block_8679 : block 8679 = true := by decide +kernel

theorem checked_S619 (b : ℕ) (hl : 8666 ≤ b) (hh : b < 8680) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8666 ∨ b = 8667 ∨ b = 8668 ∨ b = 8669 ∨ b = 8670 ∨ b = 8671 ∨ b = 8672 ∨ b = 8673 ∨ b = 8674 ∨ b = 8675 ∨ b = 8676 ∨ b = 8677 ∨ b = 8678 ∨ b = 8679 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8666
  · exact block_8667
  · exact block_8668
  · exact block_8669
  · exact block_8670
  · exact block_8671
  · exact block_8672
  · exact block_8673
  · exact block_8674
  · exact block_8675
  · exact block_8676
  · exact block_8677
  · exact block_8678
  · exact block_8679

end BFAsymptotic.ExactNode.CachedNode22
