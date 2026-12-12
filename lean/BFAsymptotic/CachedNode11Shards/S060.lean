import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_600 : block 600 = true := by decide +kernel
private theorem block_601 : block 601 = true := by decide +kernel
private theorem block_602 : block 602 = true := by decide +kernel
private theorem block_603 : block 603 = true := by decide +kernel
private theorem block_604 : block 604 = true := by decide +kernel
private theorem block_605 : block 605 = true := by decide +kernel
private theorem block_606 : block 606 = true := by decide +kernel
private theorem block_607 : block 607 = true := by decide +kernel
private theorem block_608 : block 608 = true := by decide +kernel
private theorem block_609 : block 609 = true := by decide +kernel

theorem checked_S060 (b : ℕ) (hl : 600 ≤ b) (hh : b < 610) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 600 ∨ b = 601 ∨ b = 602 ∨ b = 603 ∨ b = 604 ∨ b = 605 ∨ b = 606 ∨ b = 607 ∨ b = 608 ∨ b = 609 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_600
  · exact block_601
  · exact block_602
  · exact block_603
  · exact block_604
  · exact block_605
  · exact block_606
  · exact block_607
  · exact block_608
  · exact block_609

end BFAsymptotic.ExactNode.CachedNode11
