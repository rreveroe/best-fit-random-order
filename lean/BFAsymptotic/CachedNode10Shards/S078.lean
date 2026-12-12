import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_624 : block 624 = true := by decide +kernel
private theorem block_625 : block 625 = true := by decide +kernel
private theorem block_626 : block 626 = true := by decide +kernel
private theorem block_627 : block 627 = true := by decide +kernel
private theorem block_628 : block 628 = true := by decide +kernel
private theorem block_629 : block 629 = true := by decide +kernel
private theorem block_630 : block 630 = true := by decide +kernel
private theorem block_631 : block 631 = true := by decide +kernel

theorem checked_S078 (b : ℕ) (hl : 624 ≤ b) (hh : b < 632) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 624 ∨ b = 625 ∨ b = 626 ∨ b = 627 ∨ b = 628 ∨ b = 629 ∨ b = 630 ∨ b = 631 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_624
  · exact block_625
  · exact block_626
  · exact block_627
  · exact block_628
  · exact block_629
  · exact block_630
  · exact block_631

end BFAsymptotic.ExactNode.CachedNode10
