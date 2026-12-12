import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7686 : block 7686 = true := by decide +kernel
private theorem block_7687 : block 7687 = true := by decide +kernel
private theorem block_7688 : block 7688 = true := by decide +kernel
private theorem block_7689 : block 7689 = true := by decide +kernel
private theorem block_7690 : block 7690 = true := by decide +kernel
private theorem block_7691 : block 7691 = true := by decide +kernel
private theorem block_7692 : block 7692 = true := by decide +kernel
private theorem block_7693 : block 7693 = true := by decide +kernel
private theorem block_7694 : block 7694 = true := by decide +kernel
private theorem block_7695 : block 7695 = true := by decide +kernel
private theorem block_7696 : block 7696 = true := by decide +kernel
private theorem block_7697 : block 7697 = true := by decide +kernel
private theorem block_7698 : block 7698 = true := by decide +kernel
private theorem block_7699 : block 7699 = true := by decide +kernel

theorem checked_S549 (b : ℕ) (hl : 7686 ≤ b) (hh : b < 7700) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7686 ∨ b = 7687 ∨ b = 7688 ∨ b = 7689 ∨ b = 7690 ∨ b = 7691 ∨ b = 7692 ∨ b = 7693 ∨ b = 7694 ∨ b = 7695 ∨ b = 7696 ∨ b = 7697 ∨ b = 7698 ∨ b = 7699 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7686
  · exact block_7687
  · exact block_7688
  · exact block_7689
  · exact block_7690
  · exact block_7691
  · exact block_7692
  · exact block_7693
  · exact block_7694
  · exact block_7695
  · exact block_7696
  · exact block_7697
  · exact block_7698
  · exact block_7699

end BFAsymptotic.ExactNode.CachedNode22
