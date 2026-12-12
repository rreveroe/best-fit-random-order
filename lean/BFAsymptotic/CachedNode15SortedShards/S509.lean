import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3563 : block 3563 = true := by decide +kernel
private theorem block_3564 : block 3564 = true := by decide +kernel
private theorem block_3565 : block 3565 = true := by decide +kernel
private theorem block_3566 : block 3566 = true := by decide +kernel
private theorem block_3567 : block 3567 = true := by decide +kernel
private theorem block_3568 : block 3568 = true := by decide +kernel
private theorem block_3569 : block 3569 = true := by decide +kernel

theorem checked_S509 (b : ℕ) (hl : 3563 ≤ b) (hh : b < 3570) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3563 ∨ b = 3564 ∨ b = 3565 ∨ b = 3566 ∨ b = 3567 ∨ b = 3568 ∨ b = 3569 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3563
  · exact block_3564
  · exact block_3565
  · exact block_3566
  · exact block_3567
  · exact block_3568
  · exact block_3569

end BFAsymptotic.ExactNode.CachedNode15Sorted
