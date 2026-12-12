import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2793 : block 2793 = true := by decide +kernel
private theorem block_2794 : block 2794 = true := by decide +kernel
private theorem block_2795 : block 2795 = true := by decide +kernel
private theorem block_2796 : block 2796 = true := by decide +kernel
private theorem block_2797 : block 2797 = true := by decide +kernel
private theorem block_2798 : block 2798 = true := by decide +kernel
private theorem block_2799 : block 2799 = true := by decide +kernel

theorem checked_S399 (b : ℕ) (hl : 2793 ≤ b) (hh : b < 2800) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2793 ∨ b = 2794 ∨ b = 2795 ∨ b = 2796 ∨ b = 2797 ∨ b = 2798 ∨ b = 2799 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2793
  · exact block_2794
  · exact block_2795
  · exact block_2796
  · exact block_2797
  · exact block_2798
  · exact block_2799

end BFAsymptotic.ExactNode.CachedNode15Sorted
