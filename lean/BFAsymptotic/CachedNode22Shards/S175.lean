import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2450 : block 2450 = true := by decide +kernel
private theorem block_2451 : block 2451 = true := by decide +kernel
private theorem block_2452 : block 2452 = true := by decide +kernel
private theorem block_2453 : block 2453 = true := by decide +kernel
private theorem block_2454 : block 2454 = true := by decide +kernel
private theorem block_2455 : block 2455 = true := by decide +kernel
private theorem block_2456 : block 2456 = true := by decide +kernel
private theorem block_2457 : block 2457 = true := by decide +kernel
private theorem block_2458 : block 2458 = true := by decide +kernel
private theorem block_2459 : block 2459 = true := by decide +kernel
private theorem block_2460 : block 2460 = true := by decide +kernel
private theorem block_2461 : block 2461 = true := by decide +kernel
private theorem block_2462 : block 2462 = true := by decide +kernel
private theorem block_2463 : block 2463 = true := by decide +kernel

theorem checked_S175 (b : ℕ) (hl : 2450 ≤ b) (hh : b < 2464) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2450 ∨ b = 2451 ∨ b = 2452 ∨ b = 2453 ∨ b = 2454 ∨ b = 2455 ∨ b = 2456 ∨ b = 2457 ∨ b = 2458 ∨ b = 2459 ∨ b = 2460 ∨ b = 2461 ∨ b = 2462 ∨ b = 2463 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2450
  · exact block_2451
  · exact block_2452
  · exact block_2453
  · exact block_2454
  · exact block_2455
  · exact block_2456
  · exact block_2457
  · exact block_2458
  · exact block_2459
  · exact block_2460
  · exact block_2461
  · exact block_2462
  · exact block_2463

end BFAsymptotic.ExactNode.CachedNode22
