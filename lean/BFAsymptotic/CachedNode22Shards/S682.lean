import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9548 : block 9548 = true := by decide +kernel
private theorem block_9549 : block 9549 = true := by decide +kernel
private theorem block_9550 : block 9550 = true := by decide +kernel
private theorem block_9551 : block 9551 = true := by decide +kernel
private theorem block_9552 : block 9552 = true := by decide +kernel
private theorem block_9553 : block 9553 = true := by decide +kernel
private theorem block_9554 : block 9554 = true := by decide +kernel
private theorem block_9555 : block 9555 = true := by decide +kernel
private theorem block_9556 : block 9556 = true := by decide +kernel
private theorem block_9557 : block 9557 = true := by decide +kernel
private theorem block_9558 : block 9558 = true := by decide +kernel
private theorem block_9559 : block 9559 = true := by decide +kernel
private theorem block_9560 : block 9560 = true := by decide +kernel
private theorem block_9561 : block 9561 = true := by decide +kernel

theorem checked_S682 (b : ℕ) (hl : 9548 ≤ b) (hh : b < 9562) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9548 ∨ b = 9549 ∨ b = 9550 ∨ b = 9551 ∨ b = 9552 ∨ b = 9553 ∨ b = 9554 ∨ b = 9555 ∨ b = 9556 ∨ b = 9557 ∨ b = 9558 ∨ b = 9559 ∨ b = 9560 ∨ b = 9561 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9548
  · exact block_9549
  · exact block_9550
  · exact block_9551
  · exact block_9552
  · exact block_9553
  · exact block_9554
  · exact block_9555
  · exact block_9556
  · exact block_9557
  · exact block_9558
  · exact block_9559
  · exact block_9560
  · exact block_9561

end BFAsymptotic.ExactNode.CachedNode22
