import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9534 : block 9534 = true := by decide +kernel
private theorem block_9535 : block 9535 = true := by decide +kernel
private theorem block_9536 : block 9536 = true := by decide +kernel
private theorem block_9537 : block 9537 = true := by decide +kernel
private theorem block_9538 : block 9538 = true := by decide +kernel
private theorem block_9539 : block 9539 = true := by decide +kernel
private theorem block_9540 : block 9540 = true := by decide +kernel
private theorem block_9541 : block 9541 = true := by decide +kernel
private theorem block_9542 : block 9542 = true := by decide +kernel
private theorem block_9543 : block 9543 = true := by decide +kernel
private theorem block_9544 : block 9544 = true := by decide +kernel
private theorem block_9545 : block 9545 = true := by decide +kernel
private theorem block_9546 : block 9546 = true := by decide +kernel
private theorem block_9547 : block 9547 = true := by decide +kernel

theorem checked_S681 (b : ℕ) (hl : 9534 ≤ b) (hh : b < 9548) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9534 ∨ b = 9535 ∨ b = 9536 ∨ b = 9537 ∨ b = 9538 ∨ b = 9539 ∨ b = 9540 ∨ b = 9541 ∨ b = 9542 ∨ b = 9543 ∨ b = 9544 ∨ b = 9545 ∨ b = 9546 ∨ b = 9547 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9534
  · exact block_9535
  · exact block_9536
  · exact block_9537
  · exact block_9538
  · exact block_9539
  · exact block_9540
  · exact block_9541
  · exact block_9542
  · exact block_9543
  · exact block_9544
  · exact block_9545
  · exact block_9546
  · exact block_9547

end BFAsymptotic.ExactNode.CachedNode22
