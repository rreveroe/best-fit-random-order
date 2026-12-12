import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2744 : block 2744 = true := by decide +kernel
private theorem block_2745 : block 2745 = true := by decide +kernel
private theorem block_2746 : block 2746 = true := by decide +kernel
private theorem block_2747 : block 2747 = true := by decide +kernel
private theorem block_2748 : block 2748 = true := by decide +kernel
private theorem block_2749 : block 2749 = true := by decide +kernel
private theorem block_2750 : block 2750 = true := by decide +kernel

theorem checked_S392 (b : ℕ) (hl : 2744 ≤ b) (hh : b < 2751) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2744 ∨ b = 2745 ∨ b = 2746 ∨ b = 2747 ∨ b = 2748 ∨ b = 2749 ∨ b = 2750 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2744
  · exact block_2745
  · exact block_2746
  · exact block_2747
  · exact block_2748
  · exact block_2749
  · exact block_2750

end BFAsymptotic.ExactNode.CachedNode15Sorted
