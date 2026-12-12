import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_11130 : block 11130 = true := by decide +kernel
private theorem block_11131 : block 11131 = true := by decide +kernel
private theorem block_11132 : block 11132 = true := by decide +kernel
private theorem block_11133 : block 11133 = true := by decide +kernel
private theorem block_11134 : block 11134 = true := by decide +kernel
private theorem block_11135 : block 11135 = true := by decide +kernel
private theorem block_11136 : block 11136 = true := by decide +kernel
private theorem block_11137 : block 11137 = true := by decide +kernel
private theorem block_11138 : block 11138 = true := by decide +kernel
private theorem block_11139 : block 11139 = true := by decide +kernel
private theorem block_11140 : block 11140 = true := by decide +kernel
private theorem block_11141 : block 11141 = true := by decide +kernel
private theorem block_11142 : block 11142 = true := by decide +kernel
private theorem block_11143 : block 11143 = true := by decide +kernel

theorem checked_S795 (b : ℕ) (hl : 11130 ≤ b) (hh : b < 11144) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 11130 ∨ b = 11131 ∨ b = 11132 ∨ b = 11133 ∨ b = 11134 ∨ b = 11135 ∨ b = 11136 ∨ b = 11137 ∨ b = 11138 ∨ b = 11139 ∨ b = 11140 ∨ b = 11141 ∨ b = 11142 ∨ b = 11143 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_11130
  · exact block_11131
  · exact block_11132
  · exact block_11133
  · exact block_11134
  · exact block_11135
  · exact block_11136
  · exact block_11137
  · exact block_11138
  · exact block_11139
  · exact block_11140
  · exact block_11141
  · exact block_11142
  · exact block_11143

end BFAsymptotic.ExactNode.CachedNode22
