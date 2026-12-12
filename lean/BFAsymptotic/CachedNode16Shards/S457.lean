import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4113 : block 4113 = true := by decide +kernel
private theorem block_4114 : block 4114 = true := by decide +kernel
private theorem block_4115 : block 4115 = true := by decide +kernel
private theorem block_4116 : block 4116 = true := by decide +kernel
private theorem block_4117 : block 4117 = true := by decide +kernel
private theorem block_4118 : block 4118 = true := by decide +kernel
private theorem block_4119 : block 4119 = true := by decide +kernel
private theorem block_4120 : block 4120 = true := by decide +kernel
private theorem block_4121 : block 4121 = true := by decide +kernel

theorem checked_S457 (b : ℕ) (hl : 4113 ≤ b) (hh : b < 4122) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4113 ∨ b = 4114 ∨ b = 4115 ∨ b = 4116 ∨ b = 4117 ∨ b = 4118 ∨ b = 4119 ∨ b = 4120 ∨ b = 4121 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4113
  · exact block_4114
  · exact block_4115
  · exact block_4116
  · exact block_4117
  · exact block_4118
  · exact block_4119
  · exact block_4120
  · exact block_4121

end BFAsymptotic.ExactNode.CachedNode16
