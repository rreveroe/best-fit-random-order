import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_672 : block 672 = true := by decide +kernel
private theorem block_673 : block 673 = true := by decide +kernel
private theorem block_674 : block 674 = true := by decide +kernel
private theorem block_675 : block 675 = true := by decide +kernel
private theorem block_676 : block 676 = true := by decide +kernel
private theorem block_677 : block 677 = true := by decide +kernel
private theorem block_678 : block 678 = true := by decide +kernel
private theorem block_679 : block 679 = true := by decide +kernel
private theorem block_680 : block 680 = true := by decide +kernel
private theorem block_681 : block 681 = true := by decide +kernel
private theorem block_682 : block 682 = true := by decide +kernel
private theorem block_683 : block 683 = true := by decide +kernel
private theorem block_684 : block 684 = true := by decide +kernel
private theorem block_685 : block 685 = true := by decide +kernel

theorem checked_S048 (b : ℕ) (hl : 672 ≤ b) (hh : b < 686) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 672 ∨ b = 673 ∨ b = 674 ∨ b = 675 ∨ b = 676 ∨ b = 677 ∨ b = 678 ∨ b = 679 ∨ b = 680 ∨ b = 681 ∨ b = 682 ∨ b = 683 ∨ b = 684 ∨ b = 685 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_672
  · exact block_673
  · exact block_674
  · exact block_675
  · exact block_676
  · exact block_677
  · exact block_678
  · exact block_679
  · exact block_680
  · exact block_681
  · exact block_682
  · exact block_683
  · exact block_684
  · exact block_685

end BFAsymptotic.ExactNode.CachedNode22
