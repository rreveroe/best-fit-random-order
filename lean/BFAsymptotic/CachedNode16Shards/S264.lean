import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2376 : block 2376 = true := by decide +kernel
private theorem block_2377 : block 2377 = true := by decide +kernel
private theorem block_2378 : block 2378 = true := by decide +kernel
private theorem block_2379 : block 2379 = true := by decide +kernel
private theorem block_2380 : block 2380 = true := by decide +kernel
private theorem block_2381 : block 2381 = true := by decide +kernel
private theorem block_2382 : block 2382 = true := by decide +kernel
private theorem block_2383 : block 2383 = true := by decide +kernel
private theorem block_2384 : block 2384 = true := by decide +kernel

theorem checked_S264 (b : ℕ) (hl : 2376 ≤ b) (hh : b < 2385) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2376 ∨ b = 2377 ∨ b = 2378 ∨ b = 2379 ∨ b = 2380 ∨ b = 2381 ∨ b = 2382 ∨ b = 2383 ∨ b = 2384 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2376
  · exact block_2377
  · exact block_2378
  · exact block_2379
  · exact block_2380
  · exact block_2381
  · exact block_2382
  · exact block_2383
  · exact block_2384

end BFAsymptotic.ExactNode.CachedNode16
