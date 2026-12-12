import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_603 : block 603 = true := by decide +kernel
private theorem block_604 : block 604 = true := by decide +kernel
private theorem block_605 : block 605 = true := by decide +kernel
private theorem block_606 : block 606 = true := by decide +kernel
private theorem block_607 : block 607 = true := by decide +kernel
private theorem block_608 : block 608 = true := by decide +kernel
private theorem block_609 : block 609 = true := by decide +kernel
private theorem block_610 : block 610 = true := by decide +kernel
private theorem block_611 : block 611 = true := by decide +kernel

theorem checked_S067 (b : ℕ) (hl : 603 ≤ b) (hh : b < 612) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 603 ∨ b = 604 ∨ b = 605 ∨ b = 606 ∨ b = 607 ∨ b = 608 ∨ b = 609 ∨ b = 610 ∨ b = 611 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_603
  · exact block_604
  · exact block_605
  · exact block_606
  · exact block_607
  · exact block_608
  · exact block_609
  · exact block_610
  · exact block_611

end BFAsymptotic.ExactNode.CachedNode16
