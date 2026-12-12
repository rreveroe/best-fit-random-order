import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_602 : block 602 = true := by decide +kernel
private theorem block_603 : block 603 = true := by decide +kernel
private theorem block_604 : block 604 = true := by decide +kernel
private theorem block_605 : block 605 = true := by decide +kernel
private theorem block_606 : block 606 = true := by decide +kernel
private theorem block_607 : block 607 = true := by decide +kernel
private theorem block_608 : block 608 = true := by decide +kernel

theorem checked_S086 (b : ℕ) (hl : 602 ≤ b) (hh : b < 609) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 602 ∨ b = 603 ∨ b = 604 ∨ b = 605 ∨ b = 606 ∨ b = 607 ∨ b = 608 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_602
  · exact block_603
  · exact block_604
  · exact block_605
  · exact block_606
  · exact block_607
  · exact block_608

end BFAsymptotic.ExactNode.CachedNode15Sorted
