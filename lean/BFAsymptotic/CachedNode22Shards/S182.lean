import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2548 : block 2548 = true := by decide +kernel
private theorem block_2549 : block 2549 = true := by decide +kernel
private theorem block_2550 : block 2550 = true := by decide +kernel
private theorem block_2551 : block 2551 = true := by decide +kernel
private theorem block_2552 : block 2552 = true := by decide +kernel
private theorem block_2553 : block 2553 = true := by decide +kernel
private theorem block_2554 : block 2554 = true := by decide +kernel
private theorem block_2555 : block 2555 = true := by decide +kernel
private theorem block_2556 : block 2556 = true := by decide +kernel
private theorem block_2557 : block 2557 = true := by decide +kernel
private theorem block_2558 : block 2558 = true := by decide +kernel
private theorem block_2559 : block 2559 = true := by decide +kernel
private theorem block_2560 : block 2560 = true := by decide +kernel
private theorem block_2561 : block 2561 = true := by decide +kernel

theorem checked_S182 (b : ℕ) (hl : 2548 ≤ b) (hh : b < 2562) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2548 ∨ b = 2549 ∨ b = 2550 ∨ b = 2551 ∨ b = 2552 ∨ b = 2553 ∨ b = 2554 ∨ b = 2555 ∨ b = 2556 ∨ b = 2557 ∨ b = 2558 ∨ b = 2559 ∨ b = 2560 ∨ b = 2561 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2548
  · exact block_2549
  · exact block_2550
  · exact block_2551
  · exact block_2552
  · exact block_2553
  · exact block_2554
  · exact block_2555
  · exact block_2556
  · exact block_2557
  · exact block_2558
  · exact block_2559
  · exact block_2560
  · exact block_2561

end BFAsymptotic.ExactNode.CachedNode22
