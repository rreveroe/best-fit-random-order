import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4130 : block 4130 = true := by decide +kernel
private theorem block_4131 : block 4131 = true := by decide +kernel
private theorem block_4132 : block 4132 = true := by decide +kernel
private theorem block_4133 : block 4133 = true := by decide +kernel
private theorem block_4134 : block 4134 = true := by decide +kernel
private theorem block_4135 : block 4135 = true := by decide +kernel
private theorem block_4136 : block 4136 = true := by decide +kernel
private theorem block_4137 : block 4137 = true := by decide +kernel
private theorem block_4138 : block 4138 = true := by decide +kernel
private theorem block_4139 : block 4139 = true := by decide +kernel
private theorem block_4140 : block 4140 = true := by decide +kernel
private theorem block_4141 : block 4141 = true := by decide +kernel
private theorem block_4142 : block 4142 = true := by decide +kernel
private theorem block_4143 : block 4143 = true := by decide +kernel

theorem checked_S295 (b : ℕ) (hl : 4130 ≤ b) (hh : b < 4144) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4130 ∨ b = 4131 ∨ b = 4132 ∨ b = 4133 ∨ b = 4134 ∨ b = 4135 ∨ b = 4136 ∨ b = 4137 ∨ b = 4138 ∨ b = 4139 ∨ b = 4140 ∨ b = 4141 ∨ b = 4142 ∨ b = 4143 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4130
  · exact block_4131
  · exact block_4132
  · exact block_4133
  · exact block_4134
  · exact block_4135
  · exact block_4136
  · exact block_4137
  · exact block_4138
  · exact block_4139
  · exact block_4140
  · exact block_4141
  · exact block_4142
  · exact block_4143

end BFAsymptotic.ExactNode.CachedNode22
