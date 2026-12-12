import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3069 : block 3069 = true := by decide +kernel
private theorem block_3070 : block 3070 = true := by decide +kernel
private theorem block_3071 : block 3071 = true := by decide +kernel
private theorem block_3072 : block 3072 = true := by decide +kernel
private theorem block_3073 : block 3073 = true := by decide +kernel
private theorem block_3074 : block 3074 = true := by decide +kernel
private theorem block_3075 : block 3075 = true := by decide +kernel
private theorem block_3076 : block 3076 = true := by decide +kernel
private theorem block_3077 : block 3077 = true := by decide +kernel

theorem checked_S341 (b : ℕ) (hl : 3069 ≤ b) (hh : b < 3078) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3069 ∨ b = 3070 ∨ b = 3071 ∨ b = 3072 ∨ b = 3073 ∨ b = 3074 ∨ b = 3075 ∨ b = 3076 ∨ b = 3077 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3069
  · exact block_3070
  · exact block_3071
  · exact block_3072
  · exact block_3073
  · exact block_3074
  · exact block_3075
  · exact block_3076
  · exact block_3077

end BFAsymptotic.ExactNode.CachedNode16
