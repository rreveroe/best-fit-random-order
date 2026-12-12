import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7602 : block 7602 = true := by decide +kernel
private theorem block_7603 : block 7603 = true := by decide +kernel
private theorem block_7604 : block 7604 = true := by decide +kernel
private theorem block_7605 : block 7605 = true := by decide +kernel
private theorem block_7606 : block 7606 = true := by decide +kernel
private theorem block_7607 : block 7607 = true := by decide +kernel
private theorem block_7608 : block 7608 = true := by decide +kernel
private theorem block_7609 : block 7609 = true := by decide +kernel
private theorem block_7610 : block 7610 = true := by decide +kernel
private theorem block_7611 : block 7611 = true := by decide +kernel
private theorem block_7612 : block 7612 = true := by decide +kernel
private theorem block_7613 : block 7613 = true := by decide +kernel
private theorem block_7614 : block 7614 = true := by decide +kernel
private theorem block_7615 : block 7615 = true := by decide +kernel

theorem checked_S543 (b : ℕ) (hl : 7602 ≤ b) (hh : b < 7616) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7602 ∨ b = 7603 ∨ b = 7604 ∨ b = 7605 ∨ b = 7606 ∨ b = 7607 ∨ b = 7608 ∨ b = 7609 ∨ b = 7610 ∨ b = 7611 ∨ b = 7612 ∨ b = 7613 ∨ b = 7614 ∨ b = 7615 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7602
  · exact block_7603
  · exact block_7604
  · exact block_7605
  · exact block_7606
  · exact block_7607
  · exact block_7608
  · exact block_7609
  · exact block_7610
  · exact block_7611
  · exact block_7612
  · exact block_7613
  · exact block_7614
  · exact block_7615

end BFAsymptotic.ExactNode.CachedNode22
