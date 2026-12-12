import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9492 : block 9492 = true := by decide +kernel
private theorem block_9493 : block 9493 = true := by decide +kernel
private theorem block_9494 : block 9494 = true := by decide +kernel
private theorem block_9495 : block 9495 = true := by decide +kernel
private theorem block_9496 : block 9496 = true := by decide +kernel
private theorem block_9497 : block 9497 = true := by decide +kernel
private theorem block_9498 : block 9498 = true := by decide +kernel
private theorem block_9499 : block 9499 = true := by decide +kernel
private theorem block_9500 : block 9500 = true := by decide +kernel
private theorem block_9501 : block 9501 = true := by decide +kernel
private theorem block_9502 : block 9502 = true := by decide +kernel
private theorem block_9503 : block 9503 = true := by decide +kernel
private theorem block_9504 : block 9504 = true := by decide +kernel
private theorem block_9505 : block 9505 = true := by decide +kernel

theorem checked_S678 (b : ℕ) (hl : 9492 ≤ b) (hh : b < 9506) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9492 ∨ b = 9493 ∨ b = 9494 ∨ b = 9495 ∨ b = 9496 ∨ b = 9497 ∨ b = 9498 ∨ b = 9499 ∨ b = 9500 ∨ b = 9501 ∨ b = 9502 ∨ b = 9503 ∨ b = 9504 ∨ b = 9505 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9492
  · exact block_9493
  · exact block_9494
  · exact block_9495
  · exact block_9496
  · exact block_9497
  · exact block_9498
  · exact block_9499
  · exact block_9500
  · exact block_9501
  · exact block_9502
  · exact block_9503
  · exact block_9504
  · exact block_9505

end BFAsymptotic.ExactNode.CachedNode22
