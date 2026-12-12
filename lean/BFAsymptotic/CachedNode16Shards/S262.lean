import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2358 : block 2358 = true := by decide +kernel
private theorem block_2359 : block 2359 = true := by decide +kernel
private theorem block_2360 : block 2360 = true := by decide +kernel
private theorem block_2361 : block 2361 = true := by decide +kernel
private theorem block_2362 : block 2362 = true := by decide +kernel
private theorem block_2363 : block 2363 = true := by decide +kernel
private theorem block_2364 : block 2364 = true := by decide +kernel
private theorem block_2365 : block 2365 = true := by decide +kernel
private theorem block_2366 : block 2366 = true := by decide +kernel

theorem checked_S262 (b : ℕ) (hl : 2358 ≤ b) (hh : b < 2367) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2358 ∨ b = 2359 ∨ b = 2360 ∨ b = 2361 ∨ b = 2362 ∨ b = 2363 ∨ b = 2364 ∨ b = 2365 ∨ b = 2366 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2358
  · exact block_2359
  · exact block_2360
  · exact block_2361
  · exact block_2362
  · exact block_2363
  · exact block_2364
  · exact block_2365
  · exact block_2366

end BFAsymptotic.ExactNode.CachedNode16
