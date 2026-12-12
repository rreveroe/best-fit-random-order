import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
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
private theorem block_2373 : block 2373 = true := by decide +kernel
private theorem block_2374 : block 2374 = true := by decide +kernel
private theorem block_2375 : block 2375 = true := by decide +kernel
private theorem block_2376 : block 2376 = true := by decide +kernel
private theorem block_2377 : block 2377 = true := by decide +kernel
private theorem block_2378 : block 2378 = true := by decide +kernel
private theorem block_2379 : block 2379 = true := by decide +kernel

theorem checked_S169 (b : ℕ) (hl : 2366 ≤ b) (hh : b < 2380) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2366 ∨ b = 2367 ∨ b = 2368 ∨ b = 2369 ∨ b = 2370 ∨ b = 2371 ∨ b = 2372 ∨ b = 2373 ∨ b = 2374 ∨ b = 2375 ∨ b = 2376 ∨ b = 2377 ∨ b = 2378 ∨ b = 2379 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2366
  · exact block_2367
  · exact block_2368
  · exact block_2369
  · exact block_2370
  · exact block_2371
  · exact block_2372
  · exact block_2373
  · exact block_2374
  · exact block_2375
  · exact block_2376
  · exact block_2377
  · exact block_2378
  · exact block_2379

end BFAsymptotic.ExactNode.CachedNode22
