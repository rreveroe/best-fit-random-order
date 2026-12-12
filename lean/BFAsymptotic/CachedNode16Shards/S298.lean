import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2682 : block 2682 = true := by decide +kernel
private theorem block_2683 : block 2683 = true := by decide +kernel
private theorem block_2684 : block 2684 = true := by decide +kernel
private theorem block_2685 : block 2685 = true := by decide +kernel
private theorem block_2686 : block 2686 = true := by decide +kernel
private theorem block_2687 : block 2687 = true := by decide +kernel
private theorem block_2688 : block 2688 = true := by decide +kernel
private theorem block_2689 : block 2689 = true := by decide +kernel
private theorem block_2690 : block 2690 = true := by decide +kernel

theorem checked_S298 (b : ℕ) (hl : 2682 ≤ b) (hh : b < 2691) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2682 ∨ b = 2683 ∨ b = 2684 ∨ b = 2685 ∨ b = 2686 ∨ b = 2687 ∨ b = 2688 ∨ b = 2689 ∨ b = 2690 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2682
  · exact block_2683
  · exact block_2684
  · exact block_2685
  · exact block_2686
  · exact block_2687
  · exact block_2688
  · exact block_2689
  · exact block_2690

end BFAsymptotic.ExactNode.CachedNode16
