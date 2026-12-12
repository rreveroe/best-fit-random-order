import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4131 : block 4131 = true := by decide +kernel
private theorem block_4132 : block 4132 = true := by decide +kernel
private theorem block_4133 : block 4133 = true := by decide +kernel
private theorem block_4134 : block 4134 = true := by decide +kernel
private theorem block_4135 : block 4135 = true := by decide +kernel
private theorem block_4136 : block 4136 = true := by decide +kernel
private theorem block_4137 : block 4137 = true := by decide +kernel
private theorem block_4138 : block 4138 = true := by decide +kernel
private theorem block_4139 : block 4139 = true := by decide +kernel

theorem checked_S459 (b : ℕ) (hl : 4131 ≤ b) (hh : b < 4140) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4131 ∨ b = 4132 ∨ b = 4133 ∨ b = 4134 ∨ b = 4135 ∨ b = 4136 ∨ b = 4137 ∨ b = 4138 ∨ b = 4139 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4131
  · exact block_4132
  · exact block_4133
  · exact block_4134
  · exact block_4135
  · exact block_4136
  · exact block_4137
  · exact block_4138
  · exact block_4139

end BFAsymptotic.ExactNode.CachedNode16
