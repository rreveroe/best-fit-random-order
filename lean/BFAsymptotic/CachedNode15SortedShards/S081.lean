import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_567 : block 567 = true := by decide +kernel
private theorem block_568 : block 568 = true := by decide +kernel
private theorem block_569 : block 569 = true := by decide +kernel
private theorem block_570 : block 570 = true := by decide +kernel
private theorem block_571 : block 571 = true := by decide +kernel
private theorem block_572 : block 572 = true := by decide +kernel
private theorem block_573 : block 573 = true := by decide +kernel

theorem checked_S081 (b : ℕ) (hl : 567 ≤ b) (hh : b < 574) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 567 ∨ b = 568 ∨ b = 569 ∨ b = 570 ∨ b = 571 ∨ b = 572 ∨ b = 573 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_567
  · exact block_568
  · exact block_569
  · exact block_570
  · exact block_571
  · exact block_572
  · exact block_573

end BFAsymptotic.ExactNode.CachedNode15Sorted
