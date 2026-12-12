import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8526 : block 8526 = true := by decide +kernel
private theorem block_8527 : block 8527 = true := by decide +kernel
private theorem block_8528 : block 8528 = true := by decide +kernel
private theorem block_8529 : block 8529 = true := by decide +kernel
private theorem block_8530 : block 8530 = true := by decide +kernel
private theorem block_8531 : block 8531 = true := by decide +kernel
private theorem block_8532 : block 8532 = true := by decide +kernel
private theorem block_8533 : block 8533 = true := by decide +kernel
private theorem block_8534 : block 8534 = true := by decide +kernel
private theorem block_8535 : block 8535 = true := by decide +kernel
private theorem block_8536 : block 8536 = true := by decide +kernel
private theorem block_8537 : block 8537 = true := by decide +kernel
private theorem block_8538 : block 8538 = true := by decide +kernel
private theorem block_8539 : block 8539 = true := by decide +kernel

theorem checked_S609 (b : ℕ) (hl : 8526 ≤ b) (hh : b < 8540) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8526 ∨ b = 8527 ∨ b = 8528 ∨ b = 8529 ∨ b = 8530 ∨ b = 8531 ∨ b = 8532 ∨ b = 8533 ∨ b = 8534 ∨ b = 8535 ∨ b = 8536 ∨ b = 8537 ∨ b = 8538 ∨ b = 8539 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8526
  · exact block_8527
  · exact block_8528
  · exact block_8529
  · exact block_8530
  · exact block_8531
  · exact block_8532
  · exact block_8533
  · exact block_8534
  · exact block_8535
  · exact block_8536
  · exact block_8537
  · exact block_8538
  · exact block_8539

end BFAsymptotic.ExactNode.CachedNode22
