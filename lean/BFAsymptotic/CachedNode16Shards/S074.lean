import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_666 : block 666 = true := by decide +kernel
private theorem block_667 : block 667 = true := by decide +kernel
private theorem block_668 : block 668 = true := by decide +kernel
private theorem block_669 : block 669 = true := by decide +kernel
private theorem block_670 : block 670 = true := by decide +kernel
private theorem block_671 : block 671 = true := by decide +kernel
private theorem block_672 : block 672 = true := by decide +kernel
private theorem block_673 : block 673 = true := by decide +kernel
private theorem block_674 : block 674 = true := by decide +kernel

theorem checked_S074 (b : ℕ) (hl : 666 ≤ b) (hh : b < 675) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 666 ∨ b = 667 ∨ b = 668 ∨ b = 669 ∨ b = 670 ∨ b = 671 ∨ b = 672 ∨ b = 673 ∨ b = 674 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_666
  · exact block_667
  · exact block_668
  · exact block_669
  · exact block_670
  · exact block_671
  · exact block_672
  · exact block_673
  · exact block_674

end BFAsymptotic.ExactNode.CachedNode16
