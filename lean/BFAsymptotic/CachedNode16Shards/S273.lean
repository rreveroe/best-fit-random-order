import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2457 : block 2457 = true := by decide +kernel
private theorem block_2458 : block 2458 = true := by decide +kernel
private theorem block_2459 : block 2459 = true := by decide +kernel
private theorem block_2460 : block 2460 = true := by decide +kernel
private theorem block_2461 : block 2461 = true := by decide +kernel
private theorem block_2462 : block 2462 = true := by decide +kernel
private theorem block_2463 : block 2463 = true := by decide +kernel
private theorem block_2464 : block 2464 = true := by decide +kernel
private theorem block_2465 : block 2465 = true := by decide +kernel

theorem checked_S273 (b : ℕ) (hl : 2457 ≤ b) (hh : b < 2466) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2457 ∨ b = 2458 ∨ b = 2459 ∨ b = 2460 ∨ b = 2461 ∨ b = 2462 ∨ b = 2463 ∨ b = 2464 ∨ b = 2465 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2457
  · exact block_2458
  · exact block_2459
  · exact block_2460
  · exact block_2461
  · exact block_2462
  · exact block_2463
  · exact block_2464
  · exact block_2465

end BFAsymptotic.ExactNode.CachedNode16
