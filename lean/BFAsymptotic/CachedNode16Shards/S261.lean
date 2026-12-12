import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2349 : block 2349 = true := by decide +kernel
private theorem block_2350 : block 2350 = true := by decide +kernel
private theorem block_2351 : block 2351 = true := by decide +kernel
private theorem block_2352 : block 2352 = true := by decide +kernel
private theorem block_2353 : block 2353 = true := by decide +kernel
private theorem block_2354 : block 2354 = true := by decide +kernel
private theorem block_2355 : block 2355 = true := by decide +kernel
private theorem block_2356 : block 2356 = true := by decide +kernel
private theorem block_2357 : block 2357 = true := by decide +kernel

theorem checked_S261 (b : ℕ) (hl : 2349 ≤ b) (hh : b < 2358) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2349 ∨ b = 2350 ∨ b = 2351 ∨ b = 2352 ∨ b = 2353 ∨ b = 2354 ∨ b = 2355 ∨ b = 2356 ∨ b = 2357 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2349
  · exact block_2350
  · exact block_2351
  · exact block_2352
  · exact block_2353
  · exact block_2354
  · exact block_2355
  · exact block_2356
  · exact block_2357

end BFAsymptotic.ExactNode.CachedNode16
