import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_784 : block 784 = true := by decide +kernel
private theorem block_785 : block 785 = true := by decide +kernel
private theorem block_786 : block 786 = true := by decide +kernel
private theorem block_787 : block 787 = true := by decide +kernel
private theorem block_788 : block 788 = true := by decide +kernel
private theorem block_789 : block 789 = true := by decide +kernel
private theorem block_790 : block 790 = true := by decide +kernel
private theorem block_791 : block 791 = true := by decide +kernel

theorem checked_S098 (b : ℕ) (hl : 784 ≤ b) (hh : b < 792) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 784 ∨ b = 785 ∨ b = 786 ∨ b = 787 ∨ b = 788 ∨ b = 789 ∨ b = 790 ∨ b = 791 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_784
  · exact block_785
  · exact block_786
  · exact block_787
  · exact block_788
  · exact block_789
  · exact block_790
  · exact block_791

end BFAsymptotic.ExactNode.CachedNode10
