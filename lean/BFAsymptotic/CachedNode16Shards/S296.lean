import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2664 : block 2664 = true := by decide +kernel
private theorem block_2665 : block 2665 = true := by decide +kernel
private theorem block_2666 : block 2666 = true := by decide +kernel
private theorem block_2667 : block 2667 = true := by decide +kernel
private theorem block_2668 : block 2668 = true := by decide +kernel
private theorem block_2669 : block 2669 = true := by decide +kernel
private theorem block_2670 : block 2670 = true := by decide +kernel
private theorem block_2671 : block 2671 = true := by decide +kernel
private theorem block_2672 : block 2672 = true := by decide +kernel

theorem checked_S296 (b : ℕ) (hl : 2664 ≤ b) (hh : b < 2673) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2664 ∨ b = 2665 ∨ b = 2666 ∨ b = 2667 ∨ b = 2668 ∨ b = 2669 ∨ b = 2670 ∨ b = 2671 ∨ b = 2672 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2664
  · exact block_2665
  · exact block_2666
  · exact block_2667
  · exact block_2668
  · exact block_2669
  · exact block_2670
  · exact block_2671
  · exact block_2672

end BFAsymptotic.ExactNode.CachedNode16
