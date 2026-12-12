import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2604 : block 2604 = true := by decide +kernel
private theorem block_2605 : block 2605 = true := by decide +kernel
private theorem block_2606 : block 2606 = true := by decide +kernel
private theorem block_2607 : block 2607 = true := by decide +kernel
private theorem block_2608 : block 2608 = true := by decide +kernel
private theorem block_2609 : block 2609 = true := by decide +kernel
private theorem block_2610 : block 2610 = true := by decide +kernel

theorem checked_S372 (b : ℕ) (hl : 2604 ≤ b) (hh : b < 2611) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2604 ∨ b = 2605 ∨ b = 2606 ∨ b = 2607 ∨ b = 2608 ∨ b = 2609 ∨ b = 2610 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2604
  · exact block_2605
  · exact block_2606
  · exact block_2607
  · exact block_2608
  · exact block_2609
  · exact block_2610

end BFAsymptotic.ExactNode.CachedNode15Sorted
