import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2520 : block 2520 = true := by decide +kernel
private theorem block_2521 : block 2521 = true := by decide +kernel
private theorem block_2522 : block 2522 = true := by decide +kernel
private theorem block_2523 : block 2523 = true := by decide +kernel
private theorem block_2524 : block 2524 = true := by decide +kernel
private theorem block_2525 : block 2525 = true := by decide +kernel
private theorem block_2526 : block 2526 = true := by decide +kernel
private theorem block_2527 : block 2527 = true := by decide +kernel
private theorem block_2528 : block 2528 = true := by decide +kernel
private theorem block_2529 : block 2529 = true := by decide +kernel
private theorem block_2530 : block 2530 = true := by decide +kernel
private theorem block_2531 : block 2531 = true := by decide +kernel
private theorem block_2532 : block 2532 = true := by decide +kernel
private theorem block_2533 : block 2533 = true := by decide +kernel

theorem checked_S180 (b : ℕ) (hl : 2520 ≤ b) (hh : b < 2534) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2520 ∨ b = 2521 ∨ b = 2522 ∨ b = 2523 ∨ b = 2524 ∨ b = 2525 ∨ b = 2526 ∨ b = 2527 ∨ b = 2528 ∨ b = 2529 ∨ b = 2530 ∨ b = 2531 ∨ b = 2532 ∨ b = 2533 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2520
  · exact block_2521
  · exact block_2522
  · exact block_2523
  · exact block_2524
  · exact block_2525
  · exact block_2526
  · exact block_2527
  · exact block_2528
  · exact block_2529
  · exact block_2530
  · exact block_2531
  · exact block_2532
  · exact block_2533

end BFAsymptotic.ExactNode.CachedNode22
