import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2880 : block 2880 = true := by decide +kernel
private theorem block_2881 : block 2881 = true := by decide +kernel
private theorem block_2882 : block 2882 = true := by decide +kernel
private theorem block_2883 : block 2883 = true := by decide +kernel
private theorem block_2884 : block 2884 = true := by decide +kernel
private theorem block_2885 : block 2885 = true := by decide +kernel
private theorem block_2886 : block 2886 = true := by decide +kernel
private theorem block_2887 : block 2887 = true := by decide +kernel
private theorem block_2888 : block 2888 = true := by decide +kernel

theorem checked_S320 (b : ℕ) (hl : 2880 ≤ b) (hh : b < 2889) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2880 ∨ b = 2881 ∨ b = 2882 ∨ b = 2883 ∨ b = 2884 ∨ b = 2885 ∨ b = 2886 ∨ b = 2887 ∨ b = 2888 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2880
  · exact block_2881
  · exact block_2882
  · exact block_2883
  · exact block_2884
  · exact block_2885
  · exact block_2886
  · exact block_2887
  · exact block_2888

end BFAsymptotic.ExactNode.CachedNode16
