import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_658 : block 658 = true := by decide +kernel
private theorem block_659 : block 659 = true := by decide +kernel
private theorem block_660 : block 660 = true := by decide +kernel
private theorem block_661 : block 661 = true := by decide +kernel
private theorem block_662 : block 662 = true := by decide +kernel
private theorem block_663 : block 663 = true := by decide +kernel
private theorem block_664 : block 664 = true := by decide +kernel
private theorem block_665 : block 665 = true := by decide +kernel
private theorem block_666 : block 666 = true := by decide +kernel
private theorem block_667 : block 667 = true := by decide +kernel
private theorem block_668 : block 668 = true := by decide +kernel
private theorem block_669 : block 669 = true := by decide +kernel
private theorem block_670 : block 670 = true := by decide +kernel
private theorem block_671 : block 671 = true := by decide +kernel

theorem checked_S047 (b : ℕ) (hl : 658 ≤ b) (hh : b < 672) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 658 ∨ b = 659 ∨ b = 660 ∨ b = 661 ∨ b = 662 ∨ b = 663 ∨ b = 664 ∨ b = 665 ∨ b = 666 ∨ b = 667 ∨ b = 668 ∨ b = 669 ∨ b = 670 ∨ b = 671 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_658
  · exact block_659
  · exact block_660
  · exact block_661
  · exact block_662
  · exact block_663
  · exact block_664
  · exact block_665
  · exact block_666
  · exact block_667
  · exact block_668
  · exact block_669
  · exact block_670
  · exact block_671

end BFAsymptotic.ExactNode.CachedNode22
