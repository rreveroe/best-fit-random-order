import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2401 : block 2401 = true := by decide +kernel
private theorem block_2402 : block 2402 = true := by decide +kernel
private theorem block_2403 : block 2403 = true := by decide +kernel
private theorem block_2404 : block 2404 = true := by decide +kernel
private theorem block_2405 : block 2405 = true := by decide +kernel
private theorem block_2406 : block 2406 = true := by decide +kernel
private theorem block_2407 : block 2407 = true := by decide +kernel

theorem checked_S343 (b : ℕ) (hl : 2401 ≤ b) (hh : b < 2408) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2401 ∨ b = 2402 ∨ b = 2403 ∨ b = 2404 ∨ b = 2405 ∨ b = 2406 ∨ b = 2407 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2401
  · exact block_2402
  · exact block_2403
  · exact block_2404
  · exact block_2405
  · exact block_2406
  · exact block_2407

end BFAsymptotic.ExactNode.CachedNode15Sorted
