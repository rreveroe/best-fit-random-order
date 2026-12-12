import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3051 : block 3051 = true := by decide +kernel
private theorem block_3052 : block 3052 = true := by decide +kernel
private theorem block_3053 : block 3053 = true := by decide +kernel
private theorem block_3054 : block 3054 = true := by decide +kernel
private theorem block_3055 : block 3055 = true := by decide +kernel
private theorem block_3056 : block 3056 = true := by decide +kernel
private theorem block_3057 : block 3057 = true := by decide +kernel
private theorem block_3058 : block 3058 = true := by decide +kernel
private theorem block_3059 : block 3059 = true := by decide +kernel

theorem checked_S339 (b : ℕ) (hl : 3051 ≤ b) (hh : b < 3060) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3051 ∨ b = 3052 ∨ b = 3053 ∨ b = 3054 ∨ b = 3055 ∨ b = 3056 ∨ b = 3057 ∨ b = 3058 ∨ b = 3059 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3051
  · exact block_3052
  · exact block_3053
  · exact block_3054
  · exact block_3055
  · exact block_3056
  · exact block_3057
  · exact block_3058
  · exact block_3059

end BFAsymptotic.ExactNode.CachedNode16
