import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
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
private theorem block_609 : block 609 = true := by decide +kernel
private theorem block_610 : block 610 = true := by decide +kernel
private theorem block_611 : block 611 = true := by decide +kernel
private theorem block_612 : block 612 = true := by decide +kernel
private theorem block_613 : block 613 = true := by decide +kernel
private theorem block_614 : block 614 = true := by decide +kernel
private theorem block_615 : block 615 = true := by decide +kernel

theorem checked_S043 (b : ℕ) (hl : 602 ≤ b) (hh : b < 616) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 602 ∨ b = 603 ∨ b = 604 ∨ b = 605 ∨ b = 606 ∨ b = 607 ∨ b = 608 ∨ b = 609 ∨ b = 610 ∨ b = 611 ∨ b = 612 ∨ b = 613 ∨ b = 614 ∨ b = 615 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_602
  · exact block_603
  · exact block_604
  · exact block_605
  · exact block_606
  · exact block_607
  · exact block_608
  · exact block_609
  · exact block_610
  · exact block_611
  · exact block_612
  · exact block_613
  · exact block_614
  · exact block_615

end BFAsymptotic.ExactNode.CachedNode22
