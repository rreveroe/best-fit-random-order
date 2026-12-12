import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9716 : block 9716 = true := by decide +kernel
private theorem block_9717 : block 9717 = true := by decide +kernel
private theorem block_9718 : block 9718 = true := by decide +kernel
private theorem block_9719 : block 9719 = true := by decide +kernel
private theorem block_9720 : block 9720 = true := by decide +kernel
private theorem block_9721 : block 9721 = true := by decide +kernel
private theorem block_9722 : block 9722 = true := by decide +kernel
private theorem block_9723 : block 9723 = true := by decide +kernel
private theorem block_9724 : block 9724 = true := by decide +kernel
private theorem block_9725 : block 9725 = true := by decide +kernel
private theorem block_9726 : block 9726 = true := by decide +kernel
private theorem block_9727 : block 9727 = true := by decide +kernel
private theorem block_9728 : block 9728 = true := by decide +kernel
private theorem block_9729 : block 9729 = true := by decide +kernel

theorem checked_S694 (b : ℕ) (hl : 9716 ≤ b) (hh : b < 9730) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9716 ∨ b = 9717 ∨ b = 9718 ∨ b = 9719 ∨ b = 9720 ∨ b = 9721 ∨ b = 9722 ∨ b = 9723 ∨ b = 9724 ∨ b = 9725 ∨ b = 9726 ∨ b = 9727 ∨ b = 9728 ∨ b = 9729 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9716
  · exact block_9717
  · exact block_9718
  · exact block_9719
  · exact block_9720
  · exact block_9721
  · exact block_9722
  · exact block_9723
  · exact block_9724
  · exact block_9725
  · exact block_9726
  · exact block_9727
  · exact block_9728
  · exact block_9729

end BFAsymptotic.ExactNode.CachedNode22
