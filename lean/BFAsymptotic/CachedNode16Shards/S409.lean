import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3681 : block 3681 = true := by decide +kernel
private theorem block_3682 : block 3682 = true := by decide +kernel
private theorem block_3683 : block 3683 = true := by decide +kernel
private theorem block_3684 : block 3684 = true := by decide +kernel
private theorem block_3685 : block 3685 = true := by decide +kernel
private theorem block_3686 : block 3686 = true := by decide +kernel
private theorem block_3687 : block 3687 = true := by decide +kernel
private theorem block_3688 : block 3688 = true := by decide +kernel
private theorem block_3689 : block 3689 = true := by decide +kernel

theorem checked_S409 (b : ℕ) (hl : 3681 ≤ b) (hh : b < 3690) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3681 ∨ b = 3682 ∨ b = 3683 ∨ b = 3684 ∨ b = 3685 ∨ b = 3686 ∨ b = 3687 ∨ b = 3688 ∨ b = 3689 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3681
  · exact block_3682
  · exact block_3683
  · exact block_3684
  · exact block_3685
  · exact block_3686
  · exact block_3687
  · exact block_3688
  · exact block_3689

end BFAsymptotic.ExactNode.CachedNode16
