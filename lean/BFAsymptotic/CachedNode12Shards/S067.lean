import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_670 : block 670 = true := by decide +kernel
private theorem block_671 : block 671 = true := by decide +kernel
private theorem block_672 : block 672 = true := by decide +kernel
private theorem block_673 : block 673 = true := by decide +kernel
private theorem block_674 : block 674 = true := by decide +kernel
private theorem block_675 : block 675 = true := by decide +kernel
private theorem block_676 : block 676 = true := by decide +kernel
private theorem block_677 : block 677 = true := by decide +kernel
private theorem block_678 : block 678 = true := by decide +kernel
private theorem block_679 : block 679 = true := by decide +kernel

theorem checked_S067 (b : ℕ) (hl : 670 ≤ b) (hh : b < 680) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 670 ∨ b = 671 ∨ b = 672 ∨ b = 673 ∨ b = 674 ∨ b = 675 ∨ b = 676 ∨ b = 677 ∨ b = 678 ∨ b = 679 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_670
  · exact block_671
  · exact block_672
  · exact block_673
  · exact block_674
  · exact block_675
  · exact block_676
  · exact block_677
  · exact block_678
  · exact block_679

end BFAsymptotic.ExactNode.CachedNode12
