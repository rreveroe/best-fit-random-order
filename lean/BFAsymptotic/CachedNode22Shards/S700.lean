import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9800 : block 9800 = true := by decide +kernel
private theorem block_9801 : block 9801 = true := by decide +kernel
private theorem block_9802 : block 9802 = true := by decide +kernel
private theorem block_9803 : block 9803 = true := by decide +kernel
private theorem block_9804 : block 9804 = true := by decide +kernel
private theorem block_9805 : block 9805 = true := by decide +kernel
private theorem block_9806 : block 9806 = true := by decide +kernel
private theorem block_9807 : block 9807 = true := by decide +kernel
private theorem block_9808 : block 9808 = true := by decide +kernel
private theorem block_9809 : block 9809 = true := by decide +kernel
private theorem block_9810 : block 9810 = true := by decide +kernel
private theorem block_9811 : block 9811 = true := by decide +kernel
private theorem block_9812 : block 9812 = true := by decide +kernel
private theorem block_9813 : block 9813 = true := by decide +kernel

theorem checked_S700 (b : ℕ) (hl : 9800 ≤ b) (hh : b < 9814) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9800 ∨ b = 9801 ∨ b = 9802 ∨ b = 9803 ∨ b = 9804 ∨ b = 9805 ∨ b = 9806 ∨ b = 9807 ∨ b = 9808 ∨ b = 9809 ∨ b = 9810 ∨ b = 9811 ∨ b = 9812 ∨ b = 9813 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9800
  · exact block_9801
  · exact block_9802
  · exact block_9803
  · exact block_9804
  · exact block_9805
  · exact block_9806
  · exact block_9807
  · exact block_9808
  · exact block_9809
  · exact block_9810
  · exact block_9811
  · exact block_9812
  · exact block_9813

end BFAsymptotic.ExactNode.CachedNode22
