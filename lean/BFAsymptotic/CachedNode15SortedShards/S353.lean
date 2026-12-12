import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2471 : block 2471 = true := by decide +kernel
private theorem block_2472 : block 2472 = true := by decide +kernel
private theorem block_2473 : block 2473 = true := by decide +kernel
private theorem block_2474 : block 2474 = true := by decide +kernel
private theorem block_2475 : block 2475 = true := by decide +kernel
private theorem block_2476 : block 2476 = true := by decide +kernel
private theorem block_2477 : block 2477 = true := by decide +kernel

theorem checked_S353 (b : ℕ) (hl : 2471 ≤ b) (hh : b < 2478) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2471 ∨ b = 2472 ∨ b = 2473 ∨ b = 2474 ∨ b = 2475 ∨ b = 2476 ∨ b = 2477 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2471
  · exact block_2472
  · exact block_2473
  · exact block_2474
  · exact block_2475
  · exact block_2476
  · exact block_2477

end BFAsymptotic.ExactNode.CachedNode15Sorted
