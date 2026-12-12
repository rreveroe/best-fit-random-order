import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2604 : block 2604 = true := by decide +kernel
private theorem block_2605 : block 2605 = true := by decide +kernel
private theorem block_2606 : block 2606 = true := by decide +kernel
private theorem block_2607 : block 2607 = true := by decide +kernel
private theorem block_2608 : block 2608 = true := by decide +kernel
private theorem block_2609 : block 2609 = true := by decide +kernel
private theorem block_2610 : block 2610 = true := by decide +kernel
private theorem block_2611 : block 2611 = true := by decide +kernel
private theorem block_2612 : block 2612 = true := by decide +kernel
private theorem block_2613 : block 2613 = true := by decide +kernel
private theorem block_2614 : block 2614 = true := by decide +kernel
private theorem block_2615 : block 2615 = true := by decide +kernel
private theorem block_2616 : block 2616 = true := by decide +kernel
private theorem block_2617 : block 2617 = true := by decide +kernel

theorem checked_S186 (b : ℕ) (hl : 2604 ≤ b) (hh : b < 2618) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2604 ∨ b = 2605 ∨ b = 2606 ∨ b = 2607 ∨ b = 2608 ∨ b = 2609 ∨ b = 2610 ∨ b = 2611 ∨ b = 2612 ∨ b = 2613 ∨ b = 2614 ∨ b = 2615 ∨ b = 2616 ∨ b = 2617 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2604
  · exact block_2605
  · exact block_2606
  · exact block_2607
  · exact block_2608
  · exact block_2609
  · exact block_2610
  · exact block_2611
  · exact block_2612
  · exact block_2613
  · exact block_2614
  · exact block_2615
  · exact block_2616
  · exact block_2617

end BFAsymptotic.ExactNode.CachedNode22
