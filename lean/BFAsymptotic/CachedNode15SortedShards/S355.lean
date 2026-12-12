import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2485 : block 2485 = true := by decide +kernel
private theorem block_2486 : block 2486 = true := by decide +kernel
private theorem block_2487 : block 2487 = true := by decide +kernel
private theorem block_2488 : block 2488 = true := by decide +kernel
private theorem block_2489 : block 2489 = true := by decide +kernel
private theorem block_2490 : block 2490 = true := by decide +kernel
private theorem block_2491 : block 2491 = true := by decide +kernel

theorem checked_S355 (b : ℕ) (hl : 2485 ≤ b) (hh : b < 2492) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2485 ∨ b = 2486 ∨ b = 2487 ∨ b = 2488 ∨ b = 2489 ∨ b = 2490 ∨ b = 2491 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2485
  · exact block_2486
  · exact block_2487
  · exact block_2488
  · exact block_2489
  · exact block_2490
  · exact block_2491

end BFAsymptotic.ExactNode.CachedNode15Sorted
