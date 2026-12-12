import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2429 : block 2429 = true := by decide +kernel
private theorem block_2430 : block 2430 = true := by decide +kernel
private theorem block_2431 : block 2431 = true := by decide +kernel
private theorem block_2432 : block 2432 = true := by decide +kernel
private theorem block_2433 : block 2433 = true := by decide +kernel
private theorem block_2434 : block 2434 = true := by decide +kernel
private theorem block_2435 : block 2435 = true := by decide +kernel

theorem checked_S347 (b : ℕ) (hl : 2429 ≤ b) (hh : b < 2436) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2429 ∨ b = 2430 ∨ b = 2431 ∨ b = 2432 ∨ b = 2433 ∨ b = 2434 ∨ b = 2435 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2429
  · exact block_2430
  · exact block_2431
  · exact block_2432
  · exact block_2433
  · exact block_2434
  · exact block_2435

end BFAsymptotic.ExactNode.CachedNode15Sorted
