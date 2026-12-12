import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9674 : block 9674 = true := by decide +kernel
private theorem block_9675 : block 9675 = true := by decide +kernel
private theorem block_9676 : block 9676 = true := by decide +kernel
private theorem block_9677 : block 9677 = true := by decide +kernel
private theorem block_9678 : block 9678 = true := by decide +kernel
private theorem block_9679 : block 9679 = true := by decide +kernel
private theorem block_9680 : block 9680 = true := by decide +kernel
private theorem block_9681 : block 9681 = true := by decide +kernel
private theorem block_9682 : block 9682 = true := by decide +kernel
private theorem block_9683 : block 9683 = true := by decide +kernel
private theorem block_9684 : block 9684 = true := by decide +kernel
private theorem block_9685 : block 9685 = true := by decide +kernel
private theorem block_9686 : block 9686 = true := by decide +kernel
private theorem block_9687 : block 9687 = true := by decide +kernel

theorem checked_S691 (b : ℕ) (hl : 9674 ≤ b) (hh : b < 9688) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9674 ∨ b = 9675 ∨ b = 9676 ∨ b = 9677 ∨ b = 9678 ∨ b = 9679 ∨ b = 9680 ∨ b = 9681 ∨ b = 9682 ∨ b = 9683 ∨ b = 9684 ∨ b = 9685 ∨ b = 9686 ∨ b = 9687 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9674
  · exact block_9675
  · exact block_9676
  · exact block_9677
  · exact block_9678
  · exact block_9679
  · exact block_9680
  · exact block_9681
  · exact block_9682
  · exact block_9683
  · exact block_9684
  · exact block_9685
  · exact block_9686
  · exact block_9687

end BFAsymptotic.ExactNode.CachedNode22
