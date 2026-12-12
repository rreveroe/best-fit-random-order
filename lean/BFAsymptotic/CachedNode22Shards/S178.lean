import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2492 : block 2492 = true := by decide +kernel
private theorem block_2493 : block 2493 = true := by decide +kernel
private theorem block_2494 : block 2494 = true := by decide +kernel
private theorem block_2495 : block 2495 = true := by decide +kernel
private theorem block_2496 : block 2496 = true := by decide +kernel
private theorem block_2497 : block 2497 = true := by decide +kernel
private theorem block_2498 : block 2498 = true := by decide +kernel
private theorem block_2499 : block 2499 = true := by decide +kernel
private theorem block_2500 : block 2500 = true := by decide +kernel
private theorem block_2501 : block 2501 = true := by decide +kernel
private theorem block_2502 : block 2502 = true := by decide +kernel
private theorem block_2503 : block 2503 = true := by decide +kernel
private theorem block_2504 : block 2504 = true := by decide +kernel
private theorem block_2505 : block 2505 = true := by decide +kernel

theorem checked_S178 (b : ℕ) (hl : 2492 ≤ b) (hh : b < 2506) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2492 ∨ b = 2493 ∨ b = 2494 ∨ b = 2495 ∨ b = 2496 ∨ b = 2497 ∨ b = 2498 ∨ b = 2499 ∨ b = 2500 ∨ b = 2501 ∨ b = 2502 ∨ b = 2503 ∨ b = 2504 ∨ b = 2505 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2492
  · exact block_2493
  · exact block_2494
  · exact block_2495
  · exact block_2496
  · exact block_2497
  · exact block_2498
  · exact block_2499
  · exact block_2500
  · exact block_2501
  · exact block_2502
  · exact block_2503
  · exact block_2504
  · exact block_2505

end BFAsymptotic.ExactNode.CachedNode22
