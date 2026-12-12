import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9730 : block 9730 = true := by decide +kernel
private theorem block_9731 : block 9731 = true := by decide +kernel
private theorem block_9732 : block 9732 = true := by decide +kernel
private theorem block_9733 : block 9733 = true := by decide +kernel
private theorem block_9734 : block 9734 = true := by decide +kernel
private theorem block_9735 : block 9735 = true := by decide +kernel
private theorem block_9736 : block 9736 = true := by decide +kernel
private theorem block_9737 : block 9737 = true := by decide +kernel
private theorem block_9738 : block 9738 = true := by decide +kernel
private theorem block_9739 : block 9739 = true := by decide +kernel
private theorem block_9740 : block 9740 = true := by decide +kernel
private theorem block_9741 : block 9741 = true := by decide +kernel
private theorem block_9742 : block 9742 = true := by decide +kernel
private theorem block_9743 : block 9743 = true := by decide +kernel

theorem checked_S695 (b : ℕ) (hl : 9730 ≤ b) (hh : b < 9744) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9730 ∨ b = 9731 ∨ b = 9732 ∨ b = 9733 ∨ b = 9734 ∨ b = 9735 ∨ b = 9736 ∨ b = 9737 ∨ b = 9738 ∨ b = 9739 ∨ b = 9740 ∨ b = 9741 ∨ b = 9742 ∨ b = 9743 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9730
  · exact block_9731
  · exact block_9732
  · exact block_9733
  · exact block_9734
  · exact block_9735
  · exact block_9736
  · exact block_9737
  · exact block_9738
  · exact block_9739
  · exact block_9740
  · exact block_9741
  · exact block_9742
  · exact block_9743

end BFAsymptotic.ExactNode.CachedNode22
