import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_696 : block 696 = true := by decide +kernel
private theorem block_697 : block 697 = true := by decide +kernel
private theorem block_698 : block 698 = true := by decide +kernel
private theorem block_699 : block 699 = true := by decide +kernel
private theorem block_700 : block 700 = true := by decide +kernel
private theorem block_701 : block 701 = true := by decide +kernel
private theorem block_702 : block 702 = true := by decide +kernel
private theorem block_703 : block 703 = true := by decide +kernel

theorem checked_S087 (b : ℕ) (hl : 696 ≤ b) (hh : b < 704) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 696 ∨ b = 697 ∨ b = 698 ∨ b = 699 ∨ b = 700 ∨ b = 701 ∨ b = 702 ∨ b = 703 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_696
  · exact block_697
  · exact block_698
  · exact block_699
  · exact block_700
  · exact block_701
  · exact block_702
  · exact block_703

end BFAsymptotic.ExactNode.CachedNode10
