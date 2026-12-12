import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9562 : block 9562 = true := by decide +kernel
private theorem block_9563 : block 9563 = true := by decide +kernel
private theorem block_9564 : block 9564 = true := by decide +kernel
private theorem block_9565 : block 9565 = true := by decide +kernel
private theorem block_9566 : block 9566 = true := by decide +kernel
private theorem block_9567 : block 9567 = true := by decide +kernel
private theorem block_9568 : block 9568 = true := by decide +kernel
private theorem block_9569 : block 9569 = true := by decide +kernel
private theorem block_9570 : block 9570 = true := by decide +kernel
private theorem block_9571 : block 9571 = true := by decide +kernel
private theorem block_9572 : block 9572 = true := by decide +kernel
private theorem block_9573 : block 9573 = true := by decide +kernel
private theorem block_9574 : block 9574 = true := by decide +kernel
private theorem block_9575 : block 9575 = true := by decide +kernel

theorem checked_S683 (b : ℕ) (hl : 9562 ≤ b) (hh : b < 9576) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9562 ∨ b = 9563 ∨ b = 9564 ∨ b = 9565 ∨ b = 9566 ∨ b = 9567 ∨ b = 9568 ∨ b = 9569 ∨ b = 9570 ∨ b = 9571 ∨ b = 9572 ∨ b = 9573 ∨ b = 9574 ∨ b = 9575 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9562
  · exact block_9563
  · exact block_9564
  · exact block_9565
  · exact block_9566
  · exact block_9567
  · exact block_9568
  · exact block_9569
  · exact block_9570
  · exact block_9571
  · exact block_9572
  · exact block_9573
  · exact block_9574
  · exact block_9575

end BFAsymptotic.ExactNode.CachedNode22
