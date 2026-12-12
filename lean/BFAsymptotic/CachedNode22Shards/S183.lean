import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2562 : block 2562 = true := by decide +kernel
private theorem block_2563 : block 2563 = true := by decide +kernel
private theorem block_2564 : block 2564 = true := by decide +kernel
private theorem block_2565 : block 2565 = true := by decide +kernel
private theorem block_2566 : block 2566 = true := by decide +kernel
private theorem block_2567 : block 2567 = true := by decide +kernel
private theorem block_2568 : block 2568 = true := by decide +kernel
private theorem block_2569 : block 2569 = true := by decide +kernel
private theorem block_2570 : block 2570 = true := by decide +kernel
private theorem block_2571 : block 2571 = true := by decide +kernel
private theorem block_2572 : block 2572 = true := by decide +kernel
private theorem block_2573 : block 2573 = true := by decide +kernel
private theorem block_2574 : block 2574 = true := by decide +kernel
private theorem block_2575 : block 2575 = true := by decide +kernel

theorem checked_S183 (b : ℕ) (hl : 2562 ≤ b) (hh : b < 2576) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2562 ∨ b = 2563 ∨ b = 2564 ∨ b = 2565 ∨ b = 2566 ∨ b = 2567 ∨ b = 2568 ∨ b = 2569 ∨ b = 2570 ∨ b = 2571 ∨ b = 2572 ∨ b = 2573 ∨ b = 2574 ∨ b = 2575 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2562
  · exact block_2563
  · exact block_2564
  · exact block_2565
  · exact block_2566
  · exact block_2567
  · exact block_2568
  · exact block_2569
  · exact block_2570
  · exact block_2571
  · exact block_2572
  · exact block_2573
  · exact block_2574
  · exact block_2575

end BFAsymptotic.ExactNode.CachedNode22
