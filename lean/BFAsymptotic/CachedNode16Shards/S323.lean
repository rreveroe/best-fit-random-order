import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2907 : block 2907 = true := by decide +kernel
private theorem block_2908 : block 2908 = true := by decide +kernel
private theorem block_2909 : block 2909 = true := by decide +kernel
private theorem block_2910 : block 2910 = true := by decide +kernel
private theorem block_2911 : block 2911 = true := by decide +kernel
private theorem block_2912 : block 2912 = true := by decide +kernel
private theorem block_2913 : block 2913 = true := by decide +kernel
private theorem block_2914 : block 2914 = true := by decide +kernel
private theorem block_2915 : block 2915 = true := by decide +kernel

theorem checked_S323 (b : ℕ) (hl : 2907 ≤ b) (hh : b < 2916) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2907 ∨ b = 2908 ∨ b = 2909 ∨ b = 2910 ∨ b = 2911 ∨ b = 2912 ∨ b = 2913 ∨ b = 2914 ∨ b = 2915 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2907
  · exact block_2908
  · exact block_2909
  · exact block_2910
  · exact block_2911
  · exact block_2912
  · exact block_2913
  · exact block_2914
  · exact block_2915

end BFAsymptotic.ExactNode.CachedNode16
