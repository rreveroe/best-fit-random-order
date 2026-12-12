import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2842 : block 2842 = true := by decide +kernel
private theorem block_2843 : block 2843 = true := by decide +kernel
private theorem block_2844 : block 2844 = true := by decide +kernel
private theorem block_2845 : block 2845 = true := by decide +kernel
private theorem block_2846 : block 2846 = true := by decide +kernel
private theorem block_2847 : block 2847 = true := by decide +kernel
private theorem block_2848 : block 2848 = true := by decide +kernel
private theorem block_2849 : block 2849 = true := by decide +kernel
private theorem block_2850 : block 2850 = true := by decide +kernel
private theorem block_2851 : block 2851 = true := by decide +kernel
private theorem block_2852 : block 2852 = true := by decide +kernel
private theorem block_2853 : block 2853 = true := by decide +kernel
private theorem block_2854 : block 2854 = true := by decide +kernel
private theorem block_2855 : block 2855 = true := by decide +kernel

theorem checked_S203 (b : ℕ) (hl : 2842 ≤ b) (hh : b < 2856) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2842 ∨ b = 2843 ∨ b = 2844 ∨ b = 2845 ∨ b = 2846 ∨ b = 2847 ∨ b = 2848 ∨ b = 2849 ∨ b = 2850 ∨ b = 2851 ∨ b = 2852 ∨ b = 2853 ∨ b = 2854 ∨ b = 2855 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2842
  · exact block_2843
  · exact block_2844
  · exact block_2845
  · exact block_2846
  · exact block_2847
  · exact block_2848
  · exact block_2849
  · exact block_2850
  · exact block_2851
  · exact block_2852
  · exact block_2853
  · exact block_2854
  · exact block_2855

end BFAsymptotic.ExactNode.CachedNode22
