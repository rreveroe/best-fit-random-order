import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9520 : block 9520 = true := by decide +kernel
private theorem block_9521 : block 9521 = true := by decide +kernel
private theorem block_9522 : block 9522 = true := by decide +kernel
private theorem block_9523 : block 9523 = true := by decide +kernel
private theorem block_9524 : block 9524 = true := by decide +kernel
private theorem block_9525 : block 9525 = true := by decide +kernel
private theorem block_9526 : block 9526 = true := by decide +kernel
private theorem block_9527 : block 9527 = true := by decide +kernel
private theorem block_9528 : block 9528 = true := by decide +kernel
private theorem block_9529 : block 9529 = true := by decide +kernel
private theorem block_9530 : block 9530 = true := by decide +kernel
private theorem block_9531 : block 9531 = true := by decide +kernel
private theorem block_9532 : block 9532 = true := by decide +kernel
private theorem block_9533 : block 9533 = true := by decide +kernel

theorem checked_S680 (b : ℕ) (hl : 9520 ≤ b) (hh : b < 9534) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9520 ∨ b = 9521 ∨ b = 9522 ∨ b = 9523 ∨ b = 9524 ∨ b = 9525 ∨ b = 9526 ∨ b = 9527 ∨ b = 9528 ∨ b = 9529 ∨ b = 9530 ∨ b = 9531 ∨ b = 9532 ∨ b = 9533 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9520
  · exact block_9521
  · exact block_9522
  · exact block_9523
  · exact block_9524
  · exact block_9525
  · exact block_9526
  · exact block_9527
  · exact block_9528
  · exact block_9529
  · exact block_9530
  · exact block_9531
  · exact block_9532
  · exact block_9533

end BFAsymptotic.ExactNode.CachedNode22
