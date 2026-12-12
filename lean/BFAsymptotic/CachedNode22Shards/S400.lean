import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5600 : block 5600 = true := by decide +kernel
private theorem block_5601 : block 5601 = true := by decide +kernel
private theorem block_5602 : block 5602 = true := by decide +kernel
private theorem block_5603 : block 5603 = true := by decide +kernel
private theorem block_5604 : block 5604 = true := by decide +kernel
private theorem block_5605 : block 5605 = true := by decide +kernel
private theorem block_5606 : block 5606 = true := by decide +kernel
private theorem block_5607 : block 5607 = true := by decide +kernel
private theorem block_5608 : block 5608 = true := by decide +kernel
private theorem block_5609 : block 5609 = true := by decide +kernel
private theorem block_5610 : block 5610 = true := by decide +kernel
private theorem block_5611 : block 5611 = true := by decide +kernel
private theorem block_5612 : block 5612 = true := by decide +kernel
private theorem block_5613 : block 5613 = true := by decide +kernel

theorem checked_S400 (b : ℕ) (hl : 5600 ≤ b) (hh : b < 5614) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5600 ∨ b = 5601 ∨ b = 5602 ∨ b = 5603 ∨ b = 5604 ∨ b = 5605 ∨ b = 5606 ∨ b = 5607 ∨ b = 5608 ∨ b = 5609 ∨ b = 5610 ∨ b = 5611 ∨ b = 5612 ∨ b = 5613 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5600
  · exact block_5601
  · exact block_5602
  · exact block_5603
  · exact block_5604
  · exact block_5605
  · exact block_5606
  · exact block_5607
  · exact block_5608
  · exact block_5609
  · exact block_5610
  · exact block_5611
  · exact block_5612
  · exact block_5613

end BFAsymptotic.ExactNode.CachedNode22
