import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8778 : block 8778 = true := by decide +kernel
private theorem block_8779 : block 8779 = true := by decide +kernel
private theorem block_8780 : block 8780 = true := by decide +kernel
private theorem block_8781 : block 8781 = true := by decide +kernel
private theorem block_8782 : block 8782 = true := by decide +kernel
private theorem block_8783 : block 8783 = true := by decide +kernel
private theorem block_8784 : block 8784 = true := by decide +kernel
private theorem block_8785 : block 8785 = true := by decide +kernel
private theorem block_8786 : block 8786 = true := by decide +kernel
private theorem block_8787 : block 8787 = true := by decide +kernel
private theorem block_8788 : block 8788 = true := by decide +kernel
private theorem block_8789 : block 8789 = true := by decide +kernel
private theorem block_8790 : block 8790 = true := by decide +kernel
private theorem block_8791 : block 8791 = true := by decide +kernel

theorem checked_S627 (b : ℕ) (hl : 8778 ≤ b) (hh : b < 8792) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8778 ∨ b = 8779 ∨ b = 8780 ∨ b = 8781 ∨ b = 8782 ∨ b = 8783 ∨ b = 8784 ∨ b = 8785 ∨ b = 8786 ∨ b = 8787 ∨ b = 8788 ∨ b = 8789 ∨ b = 8790 ∨ b = 8791 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8778
  · exact block_8779
  · exact block_8780
  · exact block_8781
  · exact block_8782
  · exact block_8783
  · exact block_8784
  · exact block_8785
  · exact block_8786
  · exact block_8787
  · exact block_8788
  · exact block_8789
  · exact block_8790
  · exact block_8791

end BFAsymptotic.ExactNode.CachedNode22
