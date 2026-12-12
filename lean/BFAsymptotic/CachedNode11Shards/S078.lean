import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_780 : block 780 = true := by decide +kernel
private theorem block_781 : block 781 = true := by decide +kernel
private theorem block_782 : block 782 = true := by decide +kernel
private theorem block_783 : block 783 = true := by decide +kernel
private theorem block_784 : block 784 = true := by decide +kernel
private theorem block_785 : block 785 = true := by decide +kernel
private theorem block_786 : block 786 = true := by decide +kernel
private theorem block_787 : block 787 = true := by decide +kernel
private theorem block_788 : block 788 = true := by decide +kernel
private theorem block_789 : block 789 = true := by decide +kernel

theorem checked_S078 (b : ℕ) (hl : 780 ≤ b) (hh : b < 790) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 780 ∨ b = 781 ∨ b = 782 ∨ b = 783 ∨ b = 784 ∨ b = 785 ∨ b = 786 ∨ b = 787 ∨ b = 788 ∨ b = 789 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_780
  · exact block_781
  · exact block_782
  · exact block_783
  · exact block_784
  · exact block_785
  · exact block_786
  · exact block_787
  · exact block_788
  · exact block_789

end BFAsymptotic.ExactNode.CachedNode11
