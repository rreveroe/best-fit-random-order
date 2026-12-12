import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_756 : block 756 = true := by decide +kernel
private theorem block_757 : block 757 = true := by decide +kernel
private theorem block_758 : block 758 = true := by decide +kernel
private theorem block_759 : block 759 = true := by decide +kernel
private theorem block_760 : block 760 = true := by decide +kernel
private theorem block_761 : block 761 = true := by decide +kernel
private theorem block_762 : block 762 = true := by decide +kernel
private theorem block_763 : block 763 = true := by decide +kernel
private theorem block_764 : block 764 = true := by decide +kernel
private theorem block_765 : block 765 = true := by decide +kernel
private theorem block_766 : block 766 = true := by decide +kernel
private theorem block_767 : block 767 = true := by decide +kernel
private theorem block_768 : block 768 = true := by decide +kernel
private theorem block_769 : block 769 = true := by decide +kernel

theorem checked_S054 (b : ℕ) (hl : 756 ≤ b) (hh : b < 770) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 756 ∨ b = 757 ∨ b = 758 ∨ b = 759 ∨ b = 760 ∨ b = 761 ∨ b = 762 ∨ b = 763 ∨ b = 764 ∨ b = 765 ∨ b = 766 ∨ b = 767 ∨ b = 768 ∨ b = 769 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_756
  · exact block_757
  · exact block_758
  · exact block_759
  · exact block_760
  · exact block_761
  · exact block_762
  · exact block_763
  · exact block_764
  · exact block_765
  · exact block_766
  · exact block_767
  · exact block_768
  · exact block_769

end BFAsymptotic.ExactNode.CachedNode22
