import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8120 : block 8120 = true := by decide +kernel
private theorem block_8121 : block 8121 = true := by decide +kernel
private theorem block_8122 : block 8122 = true := by decide +kernel
private theorem block_8123 : block 8123 = true := by decide +kernel
private theorem block_8124 : block 8124 = true := by decide +kernel
private theorem block_8125 : block 8125 = true := by decide +kernel
private theorem block_8126 : block 8126 = true := by decide +kernel
private theorem block_8127 : block 8127 = true := by decide +kernel
private theorem block_8128 : block 8128 = true := by decide +kernel
private theorem block_8129 : block 8129 = true := by decide +kernel
private theorem block_8130 : block 8130 = true := by decide +kernel
private theorem block_8131 : block 8131 = true := by decide +kernel
private theorem block_8132 : block 8132 = true := by decide +kernel
private theorem block_8133 : block 8133 = true := by decide +kernel

theorem checked_S580 (b : ℕ) (hl : 8120 ≤ b) (hh : b < 8134) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8120 ∨ b = 8121 ∨ b = 8122 ∨ b = 8123 ∨ b = 8124 ∨ b = 8125 ∨ b = 8126 ∨ b = 8127 ∨ b = 8128 ∨ b = 8129 ∨ b = 8130 ∨ b = 8131 ∨ b = 8132 ∨ b = 8133 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8120
  · exact block_8121
  · exact block_8122
  · exact block_8123
  · exact block_8124
  · exact block_8125
  · exact block_8126
  · exact block_8127
  · exact block_8128
  · exact block_8129
  · exact block_8130
  · exact block_8131
  · exact block_8132
  · exact block_8133

end BFAsymptotic.ExactNode.CachedNode22
