import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2385 : block 2385 = true := by decide +kernel
private theorem block_2386 : block 2386 = true := by decide +kernel
private theorem block_2387 : block 2387 = true := by decide +kernel
private theorem block_2388 : block 2388 = true := by decide +kernel
private theorem block_2389 : block 2389 = true := by decide +kernel
private theorem block_2390 : block 2390 = true := by decide +kernel
private theorem block_2391 : block 2391 = true := by decide +kernel
private theorem block_2392 : block 2392 = true := by decide +kernel
private theorem block_2393 : block 2393 = true := by decide +kernel

theorem checked_S265 (b : ℕ) (hl : 2385 ≤ b) (hh : b < 2394) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2385 ∨ b = 2386 ∨ b = 2387 ∨ b = 2388 ∨ b = 2389 ∨ b = 2390 ∨ b = 2391 ∨ b = 2392 ∨ b = 2393 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2385
  · exact block_2386
  · exact block_2387
  · exact block_2388
  · exact block_2389
  · exact block_2390
  · exact block_2391
  · exact block_2392
  · exact block_2393

end BFAsymptotic.ExactNode.CachedNode16
