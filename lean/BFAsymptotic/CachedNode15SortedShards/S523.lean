import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3661 : block 3661 = true := by decide +kernel
private theorem block_3662 : block 3662 = true := by decide +kernel
private theorem block_3663 : block 3663 = true := by decide +kernel
private theorem block_3664 : block 3664 = true := by decide +kernel
private theorem block_3665 : block 3665 = true := by decide +kernel
private theorem block_3666 : block 3666 = true := by decide +kernel
private theorem block_3667 : block 3667 = true := by decide +kernel

theorem checked_S523 (b : ℕ) (hl : 3661 ≤ b) (hh : b < 3668) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3661 ∨ b = 3662 ∨ b = 3663 ∨ b = 3664 ∨ b = 3665 ∨ b = 3666 ∨ b = 3667 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3661
  · exact block_3662
  · exact block_3663
  · exact block_3664
  · exact block_3665
  · exact block_3666
  · exact block_3667

end BFAsymptotic.ExactNode.CachedNode15Sorted
