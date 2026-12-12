import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2529 : block 2529 = true := by decide +kernel
private theorem block_2530 : block 2530 = true := by decide +kernel
private theorem block_2531 : block 2531 = true := by decide +kernel
private theorem block_2532 : block 2532 = true := by decide +kernel
private theorem block_2533 : block 2533 = true := by decide +kernel
private theorem block_2534 : block 2534 = true := by decide +kernel
private theorem block_2535 : block 2535 = true := by decide +kernel
private theorem block_2536 : block 2536 = true := by decide +kernel
private theorem block_2537 : block 2537 = true := by decide +kernel

theorem checked_S281 (b : ℕ) (hl : 2529 ≤ b) (hh : b < 2538) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2529 ∨ b = 2530 ∨ b = 2531 ∨ b = 2532 ∨ b = 2533 ∨ b = 2534 ∨ b = 2535 ∨ b = 2536 ∨ b = 2537 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2529
  · exact block_2530
  · exact block_2531
  · exact block_2532
  · exact block_2533
  · exact block_2534
  · exact block_2535
  · exact block_2536
  · exact block_2537

end BFAsymptotic.ExactNode.CachedNode16
