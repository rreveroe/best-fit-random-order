import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9506 : block 9506 = true := by decide +kernel
private theorem block_9507 : block 9507 = true := by decide +kernel
private theorem block_9508 : block 9508 = true := by decide +kernel
private theorem block_9509 : block 9509 = true := by decide +kernel
private theorem block_9510 : block 9510 = true := by decide +kernel
private theorem block_9511 : block 9511 = true := by decide +kernel
private theorem block_9512 : block 9512 = true := by decide +kernel
private theorem block_9513 : block 9513 = true := by decide +kernel
private theorem block_9514 : block 9514 = true := by decide +kernel
private theorem block_9515 : block 9515 = true := by decide +kernel
private theorem block_9516 : block 9516 = true := by decide +kernel
private theorem block_9517 : block 9517 = true := by decide +kernel
private theorem block_9518 : block 9518 = true := by decide +kernel
private theorem block_9519 : block 9519 = true := by decide +kernel

theorem checked_S679 (b : ℕ) (hl : 9506 ≤ b) (hh : b < 9520) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9506 ∨ b = 9507 ∨ b = 9508 ∨ b = 9509 ∨ b = 9510 ∨ b = 9511 ∨ b = 9512 ∨ b = 9513 ∨ b = 9514 ∨ b = 9515 ∨ b = 9516 ∨ b = 9517 ∨ b = 9518 ∨ b = 9519 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9506
  · exact block_9507
  · exact block_9508
  · exact block_9509
  · exact block_9510
  · exact block_9511
  · exact block_9512
  · exact block_9513
  · exact block_9514
  · exact block_9515
  · exact block_9516
  · exact block_9517
  · exact block_9518
  · exact block_9519

end BFAsymptotic.ExactNode.CachedNode22
