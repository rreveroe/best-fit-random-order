import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9604 : block 9604 = true := by decide +kernel
private theorem block_9605 : block 9605 = true := by decide +kernel
private theorem block_9606 : block 9606 = true := by decide +kernel
private theorem block_9607 : block 9607 = true := by decide +kernel
private theorem block_9608 : block 9608 = true := by decide +kernel
private theorem block_9609 : block 9609 = true := by decide +kernel
private theorem block_9610 : block 9610 = true := by decide +kernel
private theorem block_9611 : block 9611 = true := by decide +kernel
private theorem block_9612 : block 9612 = true := by decide +kernel
private theorem block_9613 : block 9613 = true := by decide +kernel
private theorem block_9614 : block 9614 = true := by decide +kernel
private theorem block_9615 : block 9615 = true := by decide +kernel
private theorem block_9616 : block 9616 = true := by decide +kernel
private theorem block_9617 : block 9617 = true := by decide +kernel

theorem checked_S686 (b : ℕ) (hl : 9604 ≤ b) (hh : b < 9618) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9604 ∨ b = 9605 ∨ b = 9606 ∨ b = 9607 ∨ b = 9608 ∨ b = 9609 ∨ b = 9610 ∨ b = 9611 ∨ b = 9612 ∨ b = 9613 ∨ b = 9614 ∨ b = 9615 ∨ b = 9616 ∨ b = 9617 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9604
  · exact block_9605
  · exact block_9606
  · exact block_9607
  · exact block_9608
  · exact block_9609
  · exact block_9610
  · exact block_9611
  · exact block_9612
  · exact block_9613
  · exact block_9614
  · exact block_9615
  · exact block_9616
  · exact block_9617

end BFAsymptotic.ExactNode.CachedNode22
