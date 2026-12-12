import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_580 : block 580 = true := by decide +kernel
private theorem block_581 : block 581 = true := by decide +kernel
private theorem block_582 : block 582 = true := by decide +kernel
private theorem block_583 : block 583 = true := by decide +kernel
private theorem block_584 : block 584 = true := by decide +kernel
private theorem block_585 : block 585 = true := by decide +kernel
private theorem block_586 : block 586 = true := by decide +kernel
private theorem block_587 : block 587 = true := by decide +kernel
private theorem block_588 : block 588 = true := by decide +kernel
private theorem block_589 : block 589 = true := by decide +kernel

theorem checked_S058 (b : ℕ) (hl : 580 ≤ b) (hh : b < 590) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 580 ∨ b = 581 ∨ b = 582 ∨ b = 583 ∨ b = 584 ∨ b = 585 ∨ b = 586 ∨ b = 587 ∨ b = 588 ∨ b = 589 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_580
  · exact block_581
  · exact block_582
  · exact block_583
  · exact block_584
  · exact block_585
  · exact block_586
  · exact block_587
  · exact block_588
  · exact block_589

end BFAsymptotic.ExactNode.CachedNode12
