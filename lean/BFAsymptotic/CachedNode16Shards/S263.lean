import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2367 : block 2367 = true := by decide +kernel
private theorem block_2368 : block 2368 = true := by decide +kernel
private theorem block_2369 : block 2369 = true := by decide +kernel
private theorem block_2370 : block 2370 = true := by decide +kernel
private theorem block_2371 : block 2371 = true := by decide +kernel
private theorem block_2372 : block 2372 = true := by decide +kernel
private theorem block_2373 : block 2373 = true := by decide +kernel
private theorem block_2374 : block 2374 = true := by decide +kernel
private theorem block_2375 : block 2375 = true := by decide +kernel

theorem checked_S263 (b : ℕ) (hl : 2367 ≤ b) (hh : b < 2376) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2367 ∨ b = 2368 ∨ b = 2369 ∨ b = 2370 ∨ b = 2371 ∨ b = 2372 ∨ b = 2373 ∨ b = 2374 ∨ b = 2375 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2367
  · exact block_2368
  · exact block_2369
  · exact block_2370
  · exact block_2371
  · exact block_2372
  · exact block_2373
  · exact block_2374
  · exact block_2375

end BFAsymptotic.ExactNode.CachedNode16
