import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2562 : block 2562 = true := by decide +kernel
private theorem block_2563 : block 2563 = true := by decide +kernel
private theorem block_2564 : block 2564 = true := by decide +kernel
private theorem block_2565 : block 2565 = true := by decide +kernel
private theorem block_2566 : block 2566 = true := by decide +kernel
private theorem block_2567 : block 2567 = true := by decide +kernel
private theorem block_2568 : block 2568 = true := by decide +kernel

theorem checked_S366 (b : ℕ) (hl : 2562 ≤ b) (hh : b < 2569) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2562 ∨ b = 2563 ∨ b = 2564 ∨ b = 2565 ∨ b = 2566 ∨ b = 2567 ∨ b = 2568 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2562
  · exact block_2563
  · exact block_2564
  · exact block_2565
  · exact block_2566
  · exact block_2567
  · exact block_2568

end BFAsymptotic.ExactNode.CachedNode15Sorted
