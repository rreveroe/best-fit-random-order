import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3033 : block 3033 = true := by decide +kernel
private theorem block_3034 : block 3034 = true := by decide +kernel
private theorem block_3035 : block 3035 = true := by decide +kernel
private theorem block_3036 : block 3036 = true := by decide +kernel
private theorem block_3037 : block 3037 = true := by decide +kernel
private theorem block_3038 : block 3038 = true := by decide +kernel
private theorem block_3039 : block 3039 = true := by decide +kernel
private theorem block_3040 : block 3040 = true := by decide +kernel
private theorem block_3041 : block 3041 = true := by decide +kernel

theorem checked_S337 (b : ℕ) (hl : 3033 ≤ b) (hh : b < 3042) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3033 ∨ b = 3034 ∨ b = 3035 ∨ b = 3036 ∨ b = 3037 ∨ b = 3038 ∨ b = 3039 ∨ b = 3040 ∨ b = 3041 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3033
  · exact block_3034
  · exact block_3035
  · exact block_3036
  · exact block_3037
  · exact block_3038
  · exact block_3039
  · exact block_3040
  · exact block_3041

end BFAsymptotic.ExactNode.CachedNode16
