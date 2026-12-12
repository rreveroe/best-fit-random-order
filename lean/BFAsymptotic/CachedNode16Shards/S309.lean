import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2781 : block 2781 = true := by decide +kernel
private theorem block_2782 : block 2782 = true := by decide +kernel
private theorem block_2783 : block 2783 = true := by decide +kernel
private theorem block_2784 : block 2784 = true := by decide +kernel
private theorem block_2785 : block 2785 = true := by decide +kernel
private theorem block_2786 : block 2786 = true := by decide +kernel
private theorem block_2787 : block 2787 = true := by decide +kernel
private theorem block_2788 : block 2788 = true := by decide +kernel
private theorem block_2789 : block 2789 = true := by decide +kernel

theorem checked_S309 (b : ℕ) (hl : 2781 ≤ b) (hh : b < 2790) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2781 ∨ b = 2782 ∨ b = 2783 ∨ b = 2784 ∨ b = 2785 ∨ b = 2786 ∨ b = 2787 ∨ b = 2788 ∨ b = 2789 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2781
  · exact block_2782
  · exact block_2783
  · exact block_2784
  · exact block_2785
  · exact block_2786
  · exact block_2787
  · exact block_2788
  · exact block_2789

end BFAsymptotic.ExactNode.CachedNode16
