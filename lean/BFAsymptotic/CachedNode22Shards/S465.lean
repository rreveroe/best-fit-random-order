import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6510 : block 6510 = true := by decide +kernel
private theorem block_6511 : block 6511 = true := by decide +kernel
private theorem block_6512 : block 6512 = true := by decide +kernel
private theorem block_6513 : block 6513 = true := by decide +kernel
private theorem block_6514 : block 6514 = true := by decide +kernel
private theorem block_6515 : block 6515 = true := by decide +kernel
private theorem block_6516 : block 6516 = true := by decide +kernel
private theorem block_6517 : block 6517 = true := by decide +kernel
private theorem block_6518 : block 6518 = true := by decide +kernel
private theorem block_6519 : block 6519 = true := by decide +kernel
private theorem block_6520 : block 6520 = true := by decide +kernel
private theorem block_6521 : block 6521 = true := by decide +kernel
private theorem block_6522 : block 6522 = true := by decide +kernel
private theorem block_6523 : block 6523 = true := by decide +kernel

theorem checked_S465 (b : ℕ) (hl : 6510 ≤ b) (hh : b < 6524) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6510 ∨ b = 6511 ∨ b = 6512 ∨ b = 6513 ∨ b = 6514 ∨ b = 6515 ∨ b = 6516 ∨ b = 6517 ∨ b = 6518 ∨ b = 6519 ∨ b = 6520 ∨ b = 6521 ∨ b = 6522 ∨ b = 6523 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6510
  · exact block_6511
  · exact block_6512
  · exact block_6513
  · exact block_6514
  · exact block_6515
  · exact block_6516
  · exact block_6517
  · exact block_6518
  · exact block_6519
  · exact block_6520
  · exact block_6521
  · exact block_6522
  · exact block_6523

end BFAsymptotic.ExactNode.CachedNode22
