import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2366 : block 2366 = true := by decide +kernel
private theorem block_2367 : block 2367 = true := by decide +kernel
private theorem block_2368 : block 2368 = true := by decide +kernel
private theorem block_2369 : block 2369 = true := by decide +kernel
private theorem block_2370 : block 2370 = true := by decide +kernel
private theorem block_2371 : block 2371 = true := by decide +kernel
private theorem block_2372 : block 2372 = true := by decide +kernel

theorem checked_S338 (b : ℕ) (hl : 2366 ≤ b) (hh : b < 2373) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2366 ∨ b = 2367 ∨ b = 2368 ∨ b = 2369 ∨ b = 2370 ∨ b = 2371 ∨ b = 2372 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2366
  · exact block_2367
  · exact block_2368
  · exact block_2369
  · exact block_2370
  · exact block_2371
  · exact block_2372

end BFAsymptotic.ExactNode.CachedNode15Sorted
