import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9632 : block 9632 = true := by decide +kernel
private theorem block_9633 : block 9633 = true := by decide +kernel
private theorem block_9634 : block 9634 = true := by decide +kernel
private theorem block_9635 : block 9635 = true := by decide +kernel
private theorem block_9636 : block 9636 = true := by decide +kernel
private theorem block_9637 : block 9637 = true := by decide +kernel
private theorem block_9638 : block 9638 = true := by decide +kernel
private theorem block_9639 : block 9639 = true := by decide +kernel
private theorem block_9640 : block 9640 = true := by decide +kernel
private theorem block_9641 : block 9641 = true := by decide +kernel
private theorem block_9642 : block 9642 = true := by decide +kernel
private theorem block_9643 : block 9643 = true := by decide +kernel
private theorem block_9644 : block 9644 = true := by decide +kernel
private theorem block_9645 : block 9645 = true := by decide +kernel

theorem checked_S688 (b : ℕ) (hl : 9632 ≤ b) (hh : b < 9646) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9632 ∨ b = 9633 ∨ b = 9634 ∨ b = 9635 ∨ b = 9636 ∨ b = 9637 ∨ b = 9638 ∨ b = 9639 ∨ b = 9640 ∨ b = 9641 ∨ b = 9642 ∨ b = 9643 ∨ b = 9644 ∨ b = 9645 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9632
  · exact block_9633
  · exact block_9634
  · exact block_9635
  · exact block_9636
  · exact block_9637
  · exact block_9638
  · exact block_9639
  · exact block_9640
  · exact block_9641
  · exact block_9642
  · exact block_9643
  · exact block_9644
  · exact block_9645

end BFAsymptotic.ExactNode.CachedNode22
