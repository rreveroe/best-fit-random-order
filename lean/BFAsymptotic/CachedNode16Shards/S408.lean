import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3672 : block 3672 = true := by decide +kernel
private theorem block_3673 : block 3673 = true := by decide +kernel
private theorem block_3674 : block 3674 = true := by decide +kernel
private theorem block_3675 : block 3675 = true := by decide +kernel
private theorem block_3676 : block 3676 = true := by decide +kernel
private theorem block_3677 : block 3677 = true := by decide +kernel
private theorem block_3678 : block 3678 = true := by decide +kernel
private theorem block_3679 : block 3679 = true := by decide +kernel
private theorem block_3680 : block 3680 = true := by decide +kernel

theorem checked_S408 (b : ℕ) (hl : 3672 ≤ b) (hh : b < 3681) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3672 ∨ b = 3673 ∨ b = 3674 ∨ b = 3675 ∨ b = 3676 ∨ b = 3677 ∨ b = 3678 ∨ b = 3679 ∨ b = 3680 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3672
  · exact block_3673
  · exact block_3674
  · exact block_3675
  · exact block_3676
  · exact block_3677
  · exact block_3678
  · exact block_3679
  · exact block_3680

end BFAsymptotic.ExactNode.CachedNode16
