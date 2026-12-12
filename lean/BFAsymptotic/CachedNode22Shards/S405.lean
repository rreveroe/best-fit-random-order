import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5670 : block 5670 = true := by decide +kernel
private theorem block_5671 : block 5671 = true := by decide +kernel
private theorem block_5672 : block 5672 = true := by decide +kernel
private theorem block_5673 : block 5673 = true := by decide +kernel
private theorem block_5674 : block 5674 = true := by decide +kernel
private theorem block_5675 : block 5675 = true := by decide +kernel
private theorem block_5676 : block 5676 = true := by decide +kernel
private theorem block_5677 : block 5677 = true := by decide +kernel
private theorem block_5678 : block 5678 = true := by decide +kernel
private theorem block_5679 : block 5679 = true := by decide +kernel
private theorem block_5680 : block 5680 = true := by decide +kernel
private theorem block_5681 : block 5681 = true := by decide +kernel
private theorem block_5682 : block 5682 = true := by decide +kernel
private theorem block_5683 : block 5683 = true := by decide +kernel

theorem checked_S405 (b : ℕ) (hl : 5670 ≤ b) (hh : b < 5684) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5670 ∨ b = 5671 ∨ b = 5672 ∨ b = 5673 ∨ b = 5674 ∨ b = 5675 ∨ b = 5676 ∨ b = 5677 ∨ b = 5678 ∨ b = 5679 ∨ b = 5680 ∨ b = 5681 ∨ b = 5682 ∨ b = 5683 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5670
  · exact block_5671
  · exact block_5672
  · exact block_5673
  · exact block_5674
  · exact block_5675
  · exact block_5676
  · exact block_5677
  · exact block_5678
  · exact block_5679
  · exact block_5680
  · exact block_5681
  · exact block_5682
  · exact block_5683

end BFAsymptotic.ExactNode.CachedNode22
