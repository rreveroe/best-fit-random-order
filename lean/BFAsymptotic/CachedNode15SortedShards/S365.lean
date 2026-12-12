import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2555 : block 2555 = true := by decide +kernel
private theorem block_2556 : block 2556 = true := by decide +kernel
private theorem block_2557 : block 2557 = true := by decide +kernel
private theorem block_2558 : block 2558 = true := by decide +kernel
private theorem block_2559 : block 2559 = true := by decide +kernel
private theorem block_2560 : block 2560 = true := by decide +kernel
private theorem block_2561 : block 2561 = true := by decide +kernel

theorem checked_S365 (b : ℕ) (hl : 2555 ≤ b) (hh : b < 2562) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2555 ∨ b = 2556 ∨ b = 2557 ∨ b = 2558 ∨ b = 2559 ∨ b = 2560 ∨ b = 2561 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2555
  · exact block_2556
  · exact block_2557
  · exact block_2558
  · exact block_2559
  · exact block_2560
  · exact block_2561

end BFAsymptotic.ExactNode.CachedNode15Sorted
