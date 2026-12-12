import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3663 : block 3663 = true := by decide +kernel
private theorem block_3664 : block 3664 = true := by decide +kernel
private theorem block_3665 : block 3665 = true := by decide +kernel
private theorem block_3666 : block 3666 = true := by decide +kernel
private theorem block_3667 : block 3667 = true := by decide +kernel
private theorem block_3668 : block 3668 = true := by decide +kernel
private theorem block_3669 : block 3669 = true := by decide +kernel
private theorem block_3670 : block 3670 = true := by decide +kernel
private theorem block_3671 : block 3671 = true := by decide +kernel

theorem checked_S407 (b : ℕ) (hl : 3663 ≤ b) (hh : b < 3672) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3663 ∨ b = 3664 ∨ b = 3665 ∨ b = 3666 ∨ b = 3667 ∨ b = 3668 ∨ b = 3669 ∨ b = 3670 ∨ b = 3671 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3663
  · exact block_3664
  · exact block_3665
  · exact block_3666
  · exact block_3667
  · exact block_3668
  · exact block_3669
  · exact block_3670
  · exact block_3671

end BFAsymptotic.ExactNode.CachedNode16
