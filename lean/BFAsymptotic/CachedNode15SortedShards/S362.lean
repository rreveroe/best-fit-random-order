import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2534 : block 2534 = true := by decide +kernel
private theorem block_2535 : block 2535 = true := by decide +kernel
private theorem block_2536 : block 2536 = true := by decide +kernel
private theorem block_2537 : block 2537 = true := by decide +kernel
private theorem block_2538 : block 2538 = true := by decide +kernel
private theorem block_2539 : block 2539 = true := by decide +kernel
private theorem block_2540 : block 2540 = true := by decide +kernel

theorem checked_S362 (b : ℕ) (hl : 2534 ≤ b) (hh : b < 2541) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2534 ∨ b = 2535 ∨ b = 2536 ∨ b = 2537 ∨ b = 2538 ∨ b = 2539 ∨ b = 2540 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2534
  · exact block_2535
  · exact block_2536
  · exact block_2537
  · exact block_2538
  · exact block_2539
  · exact block_2540

end BFAsymptotic.ExactNode.CachedNode15Sorted
