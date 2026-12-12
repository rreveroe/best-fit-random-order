import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5124 : block 5124 = true := by decide +kernel
private theorem block_5125 : block 5125 = true := by decide +kernel
private theorem block_5126 : block 5126 = true := by decide +kernel
private theorem block_5127 : block 5127 = true := by decide +kernel
private theorem block_5128 : block 5128 = true := by decide +kernel
private theorem block_5129 : block 5129 = true := by decide +kernel
private theorem block_5130 : block 5130 = true := by decide +kernel
private theorem block_5131 : block 5131 = true := by decide +kernel
private theorem block_5132 : block 5132 = true := by decide +kernel
private theorem block_5133 : block 5133 = true := by decide +kernel
private theorem block_5134 : block 5134 = true := by decide +kernel
private theorem block_5135 : block 5135 = true := by decide +kernel
private theorem block_5136 : block 5136 = true := by decide +kernel
private theorem block_5137 : block 5137 = true := by decide +kernel

theorem checked_S366 (b : ℕ) (hl : 5124 ≤ b) (hh : b < 5138) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5124 ∨ b = 5125 ∨ b = 5126 ∨ b = 5127 ∨ b = 5128 ∨ b = 5129 ∨ b = 5130 ∨ b = 5131 ∨ b = 5132 ∨ b = 5133 ∨ b = 5134 ∨ b = 5135 ∨ b = 5136 ∨ b = 5137 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5124
  · exact block_5125
  · exact block_5126
  · exact block_5127
  · exact block_5128
  · exact block_5129
  · exact block_5130
  · exact block_5131
  · exact block_5132
  · exact block_5133
  · exact block_5134
  · exact block_5135
  · exact block_5136
  · exact block_5137

end BFAsymptotic.ExactNode.CachedNode22
