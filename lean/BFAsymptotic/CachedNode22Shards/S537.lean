import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7518 : block 7518 = true := by decide +kernel
private theorem block_7519 : block 7519 = true := by decide +kernel
private theorem block_7520 : block 7520 = true := by decide +kernel
private theorem block_7521 : block 7521 = true := by decide +kernel
private theorem block_7522 : block 7522 = true := by decide +kernel
private theorem block_7523 : block 7523 = true := by decide +kernel
private theorem block_7524 : block 7524 = true := by decide +kernel
private theorem block_7525 : block 7525 = true := by decide +kernel
private theorem block_7526 : block 7526 = true := by decide +kernel
private theorem block_7527 : block 7527 = true := by decide +kernel
private theorem block_7528 : block 7528 = true := by decide +kernel
private theorem block_7529 : block 7529 = true := by decide +kernel
private theorem block_7530 : block 7530 = true := by decide +kernel
private theorem block_7531 : block 7531 = true := by decide +kernel

theorem checked_S537 (b : ℕ) (hl : 7518 ≤ b) (hh : b < 7532) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7518 ∨ b = 7519 ∨ b = 7520 ∨ b = 7521 ∨ b = 7522 ∨ b = 7523 ∨ b = 7524 ∨ b = 7525 ∨ b = 7526 ∨ b = 7527 ∨ b = 7528 ∨ b = 7529 ∨ b = 7530 ∨ b = 7531 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7518
  · exact block_7519
  · exact block_7520
  · exact block_7521
  · exact block_7522
  · exact block_7523
  · exact block_7524
  · exact block_7525
  · exact block_7526
  · exact block_7527
  · exact block_7528
  · exact block_7529
  · exact block_7530
  · exact block_7531

end BFAsymptotic.ExactNode.CachedNode22
