import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2421 : block 2421 = true := by decide +kernel
private theorem block_2422 : block 2422 = true := by decide +kernel
private theorem block_2423 : block 2423 = true := by decide +kernel
private theorem block_2424 : block 2424 = true := by decide +kernel
private theorem block_2425 : block 2425 = true := by decide +kernel
private theorem block_2426 : block 2426 = true := by decide +kernel
private theorem block_2427 : block 2427 = true := by decide +kernel
private theorem block_2428 : block 2428 = true := by decide +kernel
private theorem block_2429 : block 2429 = true := by decide +kernel

theorem checked_S269 (b : ℕ) (hl : 2421 ≤ b) (hh : b < 2430) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2421 ∨ b = 2422 ∨ b = 2423 ∨ b = 2424 ∨ b = 2425 ∨ b = 2426 ∨ b = 2427 ∨ b = 2428 ∨ b = 2429 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2421
  · exact block_2422
  · exact block_2423
  · exact block_2424
  · exact block_2425
  · exact block_2426
  · exact block_2427
  · exact block_2428
  · exact block_2429

end BFAsymptotic.ExactNode.CachedNode16
