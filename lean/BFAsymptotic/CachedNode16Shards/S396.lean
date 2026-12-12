import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3564 : block 3564 = true := by decide +kernel
private theorem block_3565 : block 3565 = true := by decide +kernel
private theorem block_3566 : block 3566 = true := by decide +kernel
private theorem block_3567 : block 3567 = true := by decide +kernel
private theorem block_3568 : block 3568 = true := by decide +kernel
private theorem block_3569 : block 3569 = true := by decide +kernel
private theorem block_3570 : block 3570 = true := by decide +kernel
private theorem block_3571 : block 3571 = true := by decide +kernel
private theorem block_3572 : block 3572 = true := by decide +kernel

theorem checked_S396 (b : ℕ) (hl : 3564 ≤ b) (hh : b < 3573) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3564 ∨ b = 3565 ∨ b = 3566 ∨ b = 3567 ∨ b = 3568 ∨ b = 3569 ∨ b = 3570 ∨ b = 3571 ∨ b = 3572 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3564
  · exact block_3565
  · exact block_3566
  · exact block_3567
  · exact block_3568
  · exact block_3569
  · exact block_3570
  · exact block_3571
  · exact block_3572

end BFAsymptotic.ExactNode.CachedNode16
