import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9646 : block 9646 = true := by decide +kernel
private theorem block_9647 : block 9647 = true := by decide +kernel
private theorem block_9648 : block 9648 = true := by decide +kernel
private theorem block_9649 : block 9649 = true := by decide +kernel
private theorem block_9650 : block 9650 = true := by decide +kernel
private theorem block_9651 : block 9651 = true := by decide +kernel
private theorem block_9652 : block 9652 = true := by decide +kernel
private theorem block_9653 : block 9653 = true := by decide +kernel
private theorem block_9654 : block 9654 = true := by decide +kernel
private theorem block_9655 : block 9655 = true := by decide +kernel
private theorem block_9656 : block 9656 = true := by decide +kernel
private theorem block_9657 : block 9657 = true := by decide +kernel
private theorem block_9658 : block 9658 = true := by decide +kernel
private theorem block_9659 : block 9659 = true := by decide +kernel

theorem checked_S689 (b : ℕ) (hl : 9646 ≤ b) (hh : b < 9660) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9646 ∨ b = 9647 ∨ b = 9648 ∨ b = 9649 ∨ b = 9650 ∨ b = 9651 ∨ b = 9652 ∨ b = 9653 ∨ b = 9654 ∨ b = 9655 ∨ b = 9656 ∨ b = 9657 ∨ b = 9658 ∨ b = 9659 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9646
  · exact block_9647
  · exact block_9648
  · exact block_9649
  · exact block_9650
  · exact block_9651
  · exact block_9652
  · exact block_9653
  · exact block_9654
  · exact block_9655
  · exact block_9656
  · exact block_9657
  · exact block_9658
  · exact block_9659

end BFAsymptotic.ExactNode.CachedNode22
