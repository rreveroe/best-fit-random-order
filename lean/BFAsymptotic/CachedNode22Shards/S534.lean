import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7476 : block 7476 = true := by decide +kernel
private theorem block_7477 : block 7477 = true := by decide +kernel
private theorem block_7478 : block 7478 = true := by decide +kernel
private theorem block_7479 : block 7479 = true := by decide +kernel
private theorem block_7480 : block 7480 = true := by decide +kernel
private theorem block_7481 : block 7481 = true := by decide +kernel
private theorem block_7482 : block 7482 = true := by decide +kernel
private theorem block_7483 : block 7483 = true := by decide +kernel
private theorem block_7484 : block 7484 = true := by decide +kernel
private theorem block_7485 : block 7485 = true := by decide +kernel
private theorem block_7486 : block 7486 = true := by decide +kernel
private theorem block_7487 : block 7487 = true := by decide +kernel
private theorem block_7488 : block 7488 = true := by decide +kernel
private theorem block_7489 : block 7489 = true := by decide +kernel

theorem checked_S534 (b : ℕ) (hl : 7476 ≤ b) (hh : b < 7490) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7476 ∨ b = 7477 ∨ b = 7478 ∨ b = 7479 ∨ b = 7480 ∨ b = 7481 ∨ b = 7482 ∨ b = 7483 ∨ b = 7484 ∨ b = 7485 ∨ b = 7486 ∨ b = 7487 ∨ b = 7488 ∨ b = 7489 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7476
  · exact block_7477
  · exact block_7478
  · exact block_7479
  · exact block_7480
  · exact block_7481
  · exact block_7482
  · exact block_7483
  · exact block_7484
  · exact block_7485
  · exact block_7486
  · exact block_7487
  · exact block_7488
  · exact block_7489

end BFAsymptotic.ExactNode.CachedNode22
