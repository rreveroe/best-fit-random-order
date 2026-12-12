import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2506 : block 2506 = true := by decide +kernel
private theorem block_2507 : block 2507 = true := by decide +kernel
private theorem block_2508 : block 2508 = true := by decide +kernel
private theorem block_2509 : block 2509 = true := by decide +kernel
private theorem block_2510 : block 2510 = true := by decide +kernel
private theorem block_2511 : block 2511 = true := by decide +kernel
private theorem block_2512 : block 2512 = true := by decide +kernel

theorem checked_S358 (b : ℕ) (hl : 2506 ≤ b) (hh : b < 2513) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2506 ∨ b = 2507 ∨ b = 2508 ∨ b = 2509 ∨ b = 2510 ∨ b = 2511 ∨ b = 2512 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2506
  · exact block_2507
  · exact block_2508
  · exact block_2509
  · exact block_2510
  · exact block_2511
  · exact block_2512

end BFAsymptotic.ExactNode.CachedNode15Sorted
