import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4068 : block 4068 = true := by decide +kernel
private theorem block_4069 : block 4069 = true := by decide +kernel
private theorem block_4070 : block 4070 = true := by decide +kernel
private theorem block_4071 : block 4071 = true := by decide +kernel
private theorem block_4072 : block 4072 = true := by decide +kernel
private theorem block_4073 : block 4073 = true := by decide +kernel
private theorem block_4074 : block 4074 = true := by decide +kernel
private theorem block_4075 : block 4075 = true := by decide +kernel
private theorem block_4076 : block 4076 = true := by decide +kernel

theorem checked_S452 (b : ℕ) (hl : 4068 ≤ b) (hh : b < 4077) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4068 ∨ b = 4069 ∨ b = 4070 ∨ b = 4071 ∨ b = 4072 ∨ b = 4073 ∨ b = 4074 ∨ b = 4075 ∨ b = 4076 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4068
  · exact block_4069
  · exact block_4070
  · exact block_4071
  · exact block_4072
  · exact block_4073
  · exact block_4074
  · exact block_4075
  · exact block_4076

end BFAsymptotic.ExactNode.CachedNode16
