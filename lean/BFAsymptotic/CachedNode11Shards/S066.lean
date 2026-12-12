import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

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

theorem checked_S066 (b : ℕ) (hl : 660 ≤ b) (hh : b < 670) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 660 ∨ b = 661 ∨ b = 662 ∨ b = 663 ∨ b = 664 ∨ b = 665 ∨ b = 666 ∨ b = 667 ∨ b = 668 ∨ b = 669 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end BFAsymptotic.ExactNode.CachedNode11
