import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2765 : block 2765 = true := by decide +kernel
private theorem block_2766 : block 2766 = true := by decide +kernel
private theorem block_2767 : block 2767 = true := by decide +kernel
private theorem block_2768 : block 2768 = true := by decide +kernel
private theorem block_2769 : block 2769 = true := by decide +kernel
private theorem block_2770 : block 2770 = true := by decide +kernel
private theorem block_2771 : block 2771 = true := by decide +kernel

theorem checked_S395 (b : ℕ) (hl : 2765 ≤ b) (hh : b < 2772) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2765 ∨ b = 2766 ∨ b = 2767 ∨ b = 2768 ∨ b = 2769 ∨ b = 2770 ∨ b = 2771 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2765
  · exact block_2766
  · exact block_2767
  · exact block_2768
  · exact block_2769
  · exact block_2770
  · exact block_2771

end BFAsymptotic.ExactNode.CachedNode15Sorted
