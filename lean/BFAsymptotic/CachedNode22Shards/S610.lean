import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8540 : block 8540 = true := by decide +kernel
private theorem block_8541 : block 8541 = true := by decide +kernel
private theorem block_8542 : block 8542 = true := by decide +kernel
private theorem block_8543 : block 8543 = true := by decide +kernel
private theorem block_8544 : block 8544 = true := by decide +kernel
private theorem block_8545 : block 8545 = true := by decide +kernel
private theorem block_8546 : block 8546 = true := by decide +kernel
private theorem block_8547 : block 8547 = true := by decide +kernel
private theorem block_8548 : block 8548 = true := by decide +kernel
private theorem block_8549 : block 8549 = true := by decide +kernel
private theorem block_8550 : block 8550 = true := by decide +kernel
private theorem block_8551 : block 8551 = true := by decide +kernel
private theorem block_8552 : block 8552 = true := by decide +kernel
private theorem block_8553 : block 8553 = true := by decide +kernel

theorem checked_S610 (b : ℕ) (hl : 8540 ≤ b) (hh : b < 8554) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8540 ∨ b = 8541 ∨ b = 8542 ∨ b = 8543 ∨ b = 8544 ∨ b = 8545 ∨ b = 8546 ∨ b = 8547 ∨ b = 8548 ∨ b = 8549 ∨ b = 8550 ∨ b = 8551 ∨ b = 8552 ∨ b = 8553 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8540
  · exact block_8541
  · exact block_8542
  · exact block_8543
  · exact block_8544
  · exact block_8545
  · exact block_8546
  · exact block_8547
  · exact block_8548
  · exact block_8549
  · exact block_8550
  · exact block_8551
  · exact block_8552
  · exact block_8553

end BFAsymptotic.ExactNode.CachedNode22
