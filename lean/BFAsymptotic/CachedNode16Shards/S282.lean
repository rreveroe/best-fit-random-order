import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2538 : block 2538 = true := by decide +kernel
private theorem block_2539 : block 2539 = true := by decide +kernel
private theorem block_2540 : block 2540 = true := by decide +kernel
private theorem block_2541 : block 2541 = true := by decide +kernel
private theorem block_2542 : block 2542 = true := by decide +kernel
private theorem block_2543 : block 2543 = true := by decide +kernel
private theorem block_2544 : block 2544 = true := by decide +kernel
private theorem block_2545 : block 2545 = true := by decide +kernel
private theorem block_2546 : block 2546 = true := by decide +kernel

theorem checked_S282 (b : ℕ) (hl : 2538 ≤ b) (hh : b < 2547) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2538 ∨ b = 2539 ∨ b = 2540 ∨ b = 2541 ∨ b = 2542 ∨ b = 2543 ∨ b = 2544 ∨ b = 2545 ∨ b = 2546 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2538
  · exact block_2539
  · exact block_2540
  · exact block_2541
  · exact block_2542
  · exact block_2543
  · exact block_2544
  · exact block_2545
  · exact block_2546

end BFAsymptotic.ExactNode.CachedNode16
