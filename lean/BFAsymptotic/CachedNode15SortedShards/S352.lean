import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2464 : block 2464 = true := by decide +kernel
private theorem block_2465 : block 2465 = true := by decide +kernel
private theorem block_2466 : block 2466 = true := by decide +kernel
private theorem block_2467 : block 2467 = true := by decide +kernel
private theorem block_2468 : block 2468 = true := by decide +kernel
private theorem block_2469 : block 2469 = true := by decide +kernel
private theorem block_2470 : block 2470 = true := by decide +kernel

theorem checked_S352 (b : ℕ) (hl : 2464 ≤ b) (hh : b < 2471) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2464 ∨ b = 2465 ∨ b = 2466 ∨ b = 2467 ∨ b = 2468 ∨ b = 2469 ∨ b = 2470 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2464
  · exact block_2465
  · exact block_2466
  · exact block_2467
  · exact block_2468
  · exact block_2469
  · exact block_2470

end BFAsymptotic.ExactNode.CachedNode15Sorted
