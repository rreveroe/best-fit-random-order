import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2786 : block 2786 = true := by decide +kernel
private theorem block_2787 : block 2787 = true := by decide +kernel
private theorem block_2788 : block 2788 = true := by decide +kernel
private theorem block_2789 : block 2789 = true := by decide +kernel
private theorem block_2790 : block 2790 = true := by decide +kernel
private theorem block_2791 : block 2791 = true := by decide +kernel
private theorem block_2792 : block 2792 = true := by decide +kernel
private theorem block_2793 : block 2793 = true := by decide +kernel
private theorem block_2794 : block 2794 = true := by decide +kernel
private theorem block_2795 : block 2795 = true := by decide +kernel
private theorem block_2796 : block 2796 = true := by decide +kernel
private theorem block_2797 : block 2797 = true := by decide +kernel
private theorem block_2798 : block 2798 = true := by decide +kernel
private theorem block_2799 : block 2799 = true := by decide +kernel

theorem checked_S199 (b : ℕ) (hl : 2786 ≤ b) (hh : b < 2800) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2786 ∨ b = 2787 ∨ b = 2788 ∨ b = 2789 ∨ b = 2790 ∨ b = 2791 ∨ b = 2792 ∨ b = 2793 ∨ b = 2794 ∨ b = 2795 ∨ b = 2796 ∨ b = 2797 ∨ b = 2798 ∨ b = 2799 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2786
  · exact block_2787
  · exact block_2788
  · exact block_2789
  · exact block_2790
  · exact block_2791
  · exact block_2792
  · exact block_2793
  · exact block_2794
  · exact block_2795
  · exact block_2796
  · exact block_2797
  · exact block_2798
  · exact block_2799

end BFAsymptotic.ExactNode.CachedNode22
