import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6118 : block 6118 = true := by decide +kernel
private theorem block_6119 : block 6119 = true := by decide +kernel
private theorem block_6120 : block 6120 = true := by decide +kernel
private theorem block_6121 : block 6121 = true := by decide +kernel
private theorem block_6122 : block 6122 = true := by decide +kernel
private theorem block_6123 : block 6123 = true := by decide +kernel
private theorem block_6124 : block 6124 = true := by decide +kernel
private theorem block_6125 : block 6125 = true := by decide +kernel
private theorem block_6126 : block 6126 = true := by decide +kernel
private theorem block_6127 : block 6127 = true := by decide +kernel
private theorem block_6128 : block 6128 = true := by decide +kernel
private theorem block_6129 : block 6129 = true := by decide +kernel
private theorem block_6130 : block 6130 = true := by decide +kernel
private theorem block_6131 : block 6131 = true := by decide +kernel

theorem checked_S437 (b : ℕ) (hl : 6118 ≤ b) (hh : b < 6132) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6118 ∨ b = 6119 ∨ b = 6120 ∨ b = 6121 ∨ b = 6122 ∨ b = 6123 ∨ b = 6124 ∨ b = 6125 ∨ b = 6126 ∨ b = 6127 ∨ b = 6128 ∨ b = 6129 ∨ b = 6130 ∨ b = 6131 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6118
  · exact block_6119
  · exact block_6120
  · exact block_6121
  · exact block_6122
  · exact block_6123
  · exact block_6124
  · exact block_6125
  · exact block_6126
  · exact block_6127
  · exact block_6128
  · exact block_6129
  · exact block_6130
  · exact block_6131

end BFAsymptotic.ExactNode.CachedNode22
