import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5586 : block 5586 = true := by decide +kernel
private theorem block_5587 : block 5587 = true := by decide +kernel
private theorem block_5588 : block 5588 = true := by decide +kernel
private theorem block_5589 : block 5589 = true := by decide +kernel
private theorem block_5590 : block 5590 = true := by decide +kernel
private theorem block_5591 : block 5591 = true := by decide +kernel
private theorem block_5592 : block 5592 = true := by decide +kernel
private theorem block_5593 : block 5593 = true := by decide +kernel
private theorem block_5594 : block 5594 = true := by decide +kernel
private theorem block_5595 : block 5595 = true := by decide +kernel
private theorem block_5596 : block 5596 = true := by decide +kernel
private theorem block_5597 : block 5597 = true := by decide +kernel
private theorem block_5598 : block 5598 = true := by decide +kernel
private theorem block_5599 : block 5599 = true := by decide +kernel

theorem checked_S399 (b : ℕ) (hl : 5586 ≤ b) (hh : b < 5600) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5586 ∨ b = 5587 ∨ b = 5588 ∨ b = 5589 ∨ b = 5590 ∨ b = 5591 ∨ b = 5592 ∨ b = 5593 ∨ b = 5594 ∨ b = 5595 ∨ b = 5596 ∨ b = 5597 ∨ b = 5598 ∨ b = 5599 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5586
  · exact block_5587
  · exact block_5588
  · exact block_5589
  · exact block_5590
  · exact block_5591
  · exact block_5592
  · exact block_5593
  · exact block_5594
  · exact block_5595
  · exact block_5596
  · exact block_5597
  · exact block_5598
  · exact block_5599

end BFAsymptotic.ExactNode.CachedNode22
