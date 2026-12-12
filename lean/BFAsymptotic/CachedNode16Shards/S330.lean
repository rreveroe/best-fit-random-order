import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2970 : block 2970 = true := by decide +kernel
private theorem block_2971 : block 2971 = true := by decide +kernel
private theorem block_2972 : block 2972 = true := by decide +kernel
private theorem block_2973 : block 2973 = true := by decide +kernel
private theorem block_2974 : block 2974 = true := by decide +kernel
private theorem block_2975 : block 2975 = true := by decide +kernel
private theorem block_2976 : block 2976 = true := by decide +kernel
private theorem block_2977 : block 2977 = true := by decide +kernel
private theorem block_2978 : block 2978 = true := by decide +kernel

theorem checked_S330 (b : ℕ) (hl : 2970 ≤ b) (hh : b < 2979) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2970 ∨ b = 2971 ∨ b = 2972 ∨ b = 2973 ∨ b = 2974 ∨ b = 2975 ∨ b = 2976 ∨ b = 2977 ∨ b = 2978 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2970
  · exact block_2971
  · exact block_2972
  · exact block_2973
  · exact block_2974
  · exact block_2975
  · exact block_2976
  · exact block_2977
  · exact block_2978

end BFAsymptotic.ExactNode.CachedNode16
