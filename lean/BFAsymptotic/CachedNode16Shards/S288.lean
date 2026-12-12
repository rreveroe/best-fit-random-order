import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2592 : block 2592 = true := by decide +kernel
private theorem block_2593 : block 2593 = true := by decide +kernel
private theorem block_2594 : block 2594 = true := by decide +kernel
private theorem block_2595 : block 2595 = true := by decide +kernel
private theorem block_2596 : block 2596 = true := by decide +kernel
private theorem block_2597 : block 2597 = true := by decide +kernel
private theorem block_2598 : block 2598 = true := by decide +kernel
private theorem block_2599 : block 2599 = true := by decide +kernel
private theorem block_2600 : block 2600 = true := by decide +kernel

theorem checked_S288 (b : ℕ) (hl : 2592 ≤ b) (hh : b < 2601) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2592 ∨ b = 2593 ∨ b = 2594 ∨ b = 2595 ∨ b = 2596 ∨ b = 2597 ∨ b = 2598 ∨ b = 2599 ∨ b = 2600 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2592
  · exact block_2593
  · exact block_2594
  · exact block_2595
  · exact block_2596
  · exact block_2597
  · exact block_2598
  · exact block_2599
  · exact block_2600

end BFAsymptotic.ExactNode.CachedNode16
