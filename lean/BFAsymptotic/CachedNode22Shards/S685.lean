import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9590 : block 9590 = true := by decide +kernel
private theorem block_9591 : block 9591 = true := by decide +kernel
private theorem block_9592 : block 9592 = true := by decide +kernel
private theorem block_9593 : block 9593 = true := by decide +kernel
private theorem block_9594 : block 9594 = true := by decide +kernel
private theorem block_9595 : block 9595 = true := by decide +kernel
private theorem block_9596 : block 9596 = true := by decide +kernel
private theorem block_9597 : block 9597 = true := by decide +kernel
private theorem block_9598 : block 9598 = true := by decide +kernel
private theorem block_9599 : block 9599 = true := by decide +kernel
private theorem block_9600 : block 9600 = true := by decide +kernel
private theorem block_9601 : block 9601 = true := by decide +kernel
private theorem block_9602 : block 9602 = true := by decide +kernel
private theorem block_9603 : block 9603 = true := by decide +kernel

theorem checked_S685 (b : ℕ) (hl : 9590 ≤ b) (hh : b < 9604) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9590 ∨ b = 9591 ∨ b = 9592 ∨ b = 9593 ∨ b = 9594 ∨ b = 9595 ∨ b = 9596 ∨ b = 9597 ∨ b = 9598 ∨ b = 9599 ∨ b = 9600 ∨ b = 9601 ∨ b = 9602 ∨ b = 9603 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9590
  · exact block_9591
  · exact block_9592
  · exact block_9593
  · exact block_9594
  · exact block_9595
  · exact block_9596
  · exact block_9597
  · exact block_9598
  · exact block_9599
  · exact block_9600
  · exact block_9601
  · exact block_9602
  · exact block_9603

end BFAsymptotic.ExactNode.CachedNode22
