import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2352 : block 2352 = true := by decide +kernel
private theorem block_2353 : block 2353 = true := by decide +kernel
private theorem block_2354 : block 2354 = true := by decide +kernel
private theorem block_2355 : block 2355 = true := by decide +kernel
private theorem block_2356 : block 2356 = true := by decide +kernel
private theorem block_2357 : block 2357 = true := by decide +kernel
private theorem block_2358 : block 2358 = true := by decide +kernel
private theorem block_2359 : block 2359 = true := by decide +kernel
private theorem block_2360 : block 2360 = true := by decide +kernel
private theorem block_2361 : block 2361 = true := by decide +kernel
private theorem block_2362 : block 2362 = true := by decide +kernel
private theorem block_2363 : block 2363 = true := by decide +kernel
private theorem block_2364 : block 2364 = true := by decide +kernel
private theorem block_2365 : block 2365 = true := by decide +kernel

theorem checked_S168 (b : ℕ) (hl : 2352 ≤ b) (hh : b < 2366) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2352 ∨ b = 2353 ∨ b = 2354 ∨ b = 2355 ∨ b = 2356 ∨ b = 2357 ∨ b = 2358 ∨ b = 2359 ∨ b = 2360 ∨ b = 2361 ∨ b = 2362 ∨ b = 2363 ∨ b = 2364 ∨ b = 2365 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2352
  · exact block_2353
  · exact block_2354
  · exact block_2355
  · exact block_2356
  · exact block_2357
  · exact block_2358
  · exact block_2359
  · exact block_2360
  · exact block_2361
  · exact block_2362
  · exact block_2363
  · exact block_2364
  · exact block_2365

end BFAsymptotic.ExactNode.CachedNode22
