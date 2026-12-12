import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3066 : block 3066 = true := by decide +kernel
private theorem block_3067 : block 3067 = true := by decide +kernel
private theorem block_3068 : block 3068 = true := by decide +kernel
private theorem block_3069 : block 3069 = true := by decide +kernel
private theorem block_3070 : block 3070 = true := by decide +kernel
private theorem block_3071 : block 3071 = true := by decide +kernel
private theorem block_3072 : block 3072 = true := by decide +kernel
private theorem block_3073 : block 3073 = true := by decide +kernel
private theorem block_3074 : block 3074 = true := by decide +kernel
private theorem block_3075 : block 3075 = true := by decide +kernel
private theorem block_3076 : block 3076 = true := by decide +kernel
private theorem block_3077 : block 3077 = true := by decide +kernel
private theorem block_3078 : block 3078 = true := by decide +kernel
private theorem block_3079 : block 3079 = true := by decide +kernel

theorem checked_S219 (b : ℕ) (hl : 3066 ≤ b) (hh : b < 3080) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3066 ∨ b = 3067 ∨ b = 3068 ∨ b = 3069 ∨ b = 3070 ∨ b = 3071 ∨ b = 3072 ∨ b = 3073 ∨ b = 3074 ∨ b = 3075 ∨ b = 3076 ∨ b = 3077 ∨ b = 3078 ∨ b = 3079 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3066
  · exact block_3067
  · exact block_3068
  · exact block_3069
  · exact block_3070
  · exact block_3071
  · exact block_3072
  · exact block_3073
  · exact block_3074
  · exact block_3075
  · exact block_3076
  · exact block_3077
  · exact block_3078
  · exact block_3079

end BFAsymptotic.ExactNode.CachedNode22
