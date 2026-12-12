import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2628 : block 2628 = true := by decide +kernel
private theorem block_2629 : block 2629 = true := by decide +kernel
private theorem block_2630 : block 2630 = true := by decide +kernel
private theorem block_2631 : block 2631 = true := by decide +kernel
private theorem block_2632 : block 2632 = true := by decide +kernel
private theorem block_2633 : block 2633 = true := by decide +kernel
private theorem block_2634 : block 2634 = true := by decide +kernel
private theorem block_2635 : block 2635 = true := by decide +kernel
private theorem block_2636 : block 2636 = true := by decide +kernel

theorem checked_S292 (b : ℕ) (hl : 2628 ≤ b) (hh : b < 2637) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2628 ∨ b = 2629 ∨ b = 2630 ∨ b = 2631 ∨ b = 2632 ∨ b = 2633 ∨ b = 2634 ∨ b = 2635 ∨ b = 2636 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2628
  · exact block_2629
  · exact block_2630
  · exact block_2631
  · exact block_2632
  · exact block_2633
  · exact block_2634
  · exact block_2635
  · exact block_2636

end BFAsymptotic.ExactNode.CachedNode16
