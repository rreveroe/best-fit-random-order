import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2590 : block 2590 = true := by decide +kernel
private theorem block_2591 : block 2591 = true := by decide +kernel
private theorem block_2592 : block 2592 = true := by decide +kernel
private theorem block_2593 : block 2593 = true := by decide +kernel
private theorem block_2594 : block 2594 = true := by decide +kernel
private theorem block_2595 : block 2595 = true := by decide +kernel
private theorem block_2596 : block 2596 = true := by decide +kernel
private theorem block_2597 : block 2597 = true := by decide +kernel
private theorem block_2598 : block 2598 = true := by decide +kernel
private theorem block_2599 : block 2599 = true := by decide +kernel
private theorem block_2600 : block 2600 = true := by decide +kernel
private theorem block_2601 : block 2601 = true := by decide +kernel
private theorem block_2602 : block 2602 = true := by decide +kernel
private theorem block_2603 : block 2603 = true := by decide +kernel

theorem checked_S185 (b : ℕ) (hl : 2590 ≤ b) (hh : b < 2604) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2590 ∨ b = 2591 ∨ b = 2592 ∨ b = 2593 ∨ b = 2594 ∨ b = 2595 ∨ b = 2596 ∨ b = 2597 ∨ b = 2598 ∨ b = 2599 ∨ b = 2600 ∨ b = 2601 ∨ b = 2602 ∨ b = 2603 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2590
  · exact block_2591
  · exact block_2592
  · exact block_2593
  · exact block_2594
  · exact block_2595
  · exact block_2596
  · exact block_2597
  · exact block_2598
  · exact block_2599
  · exact block_2600
  · exact block_2601
  · exact block_2602
  · exact block_2603

end BFAsymptotic.ExactNode.CachedNode22
