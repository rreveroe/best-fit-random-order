import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2415 : block 2415 = true := by decide +kernel
private theorem block_2416 : block 2416 = true := by decide +kernel
private theorem block_2417 : block 2417 = true := by decide +kernel
private theorem block_2418 : block 2418 = true := by decide +kernel
private theorem block_2419 : block 2419 = true := by decide +kernel
private theorem block_2420 : block 2420 = true := by decide +kernel
private theorem block_2421 : block 2421 = true := by decide +kernel

theorem checked_S345 (b : ℕ) (hl : 2415 ≤ b) (hh : b < 2422) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2415 ∨ b = 2416 ∨ b = 2417 ∨ b = 2418 ∨ b = 2419 ∨ b = 2420 ∨ b = 2421 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2415
  · exact block_2416
  · exact block_2417
  · exact block_2418
  · exact block_2419
  · exact block_2420
  · exact block_2421

end BFAsymptotic.ExactNode.CachedNode15Sorted
