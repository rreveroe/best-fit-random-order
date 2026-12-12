import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2790 : block 2790 = true := by decide +kernel
private theorem block_2791 : block 2791 = true := by decide +kernel
private theorem block_2792 : block 2792 = true := by decide +kernel
private theorem block_2793 : block 2793 = true := by decide +kernel
private theorem block_2794 : block 2794 = true := by decide +kernel
private theorem block_2795 : block 2795 = true := by decide +kernel
private theorem block_2796 : block 2796 = true := by decide +kernel
private theorem block_2797 : block 2797 = true := by decide +kernel
private theorem block_2798 : block 2798 = true := by decide +kernel

theorem checked_S310 (b : ℕ) (hl : 2790 ≤ b) (hh : b < 2799) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2790 ∨ b = 2791 ∨ b = 2792 ∨ b = 2793 ∨ b = 2794 ∨ b = 2795 ∨ b = 2796 ∨ b = 2797 ∨ b = 2798 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2790
  · exact block_2791
  · exact block_2792
  · exact block_2793
  · exact block_2794
  · exact block_2795
  · exact block_2796
  · exact block_2797
  · exact block_2798

end BFAsymptotic.ExactNode.CachedNode16
