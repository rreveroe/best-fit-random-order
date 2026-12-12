import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2569 : block 2569 = true := by decide +kernel
private theorem block_2570 : block 2570 = true := by decide +kernel
private theorem block_2571 : block 2571 = true := by decide +kernel
private theorem block_2572 : block 2572 = true := by decide +kernel
private theorem block_2573 : block 2573 = true := by decide +kernel
private theorem block_2574 : block 2574 = true := by decide +kernel
private theorem block_2575 : block 2575 = true := by decide +kernel

theorem checked_S367 (b : ℕ) (hl : 2569 ≤ b) (hh : b < 2576) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2569 ∨ b = 2570 ∨ b = 2571 ∨ b = 2572 ∨ b = 2573 ∨ b = 2574 ∨ b = 2575 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2569
  · exact block_2570
  · exact block_2571
  · exact block_2572
  · exact block_2573
  · exact block_2574
  · exact block_2575

end BFAsymptotic.ExactNode.CachedNode15Sorted
