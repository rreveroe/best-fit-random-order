import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_11116 : block 11116 = true := by decide +kernel
private theorem block_11117 : block 11117 = true := by decide +kernel
private theorem block_11118 : block 11118 = true := by decide +kernel
private theorem block_11119 : block 11119 = true := by decide +kernel
private theorem block_11120 : block 11120 = true := by decide +kernel
private theorem block_11121 : block 11121 = true := by decide +kernel
private theorem block_11122 : block 11122 = true := by decide +kernel
private theorem block_11123 : block 11123 = true := by decide +kernel
private theorem block_11124 : block 11124 = true := by decide +kernel
private theorem block_11125 : block 11125 = true := by decide +kernel
private theorem block_11126 : block 11126 = true := by decide +kernel
private theorem block_11127 : block 11127 = true := by decide +kernel
private theorem block_11128 : block 11128 = true := by decide +kernel
private theorem block_11129 : block 11129 = true := by decide +kernel

theorem checked_S794 (b : ℕ) (hl : 11116 ≤ b) (hh : b < 11130) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 11116 ∨ b = 11117 ∨ b = 11118 ∨ b = 11119 ∨ b = 11120 ∨ b = 11121 ∨ b = 11122 ∨ b = 11123 ∨ b = 11124 ∨ b = 11125 ∨ b = 11126 ∨ b = 11127 ∨ b = 11128 ∨ b = 11129 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_11116
  · exact block_11117
  · exact block_11118
  · exact block_11119
  · exact block_11120
  · exact block_11121
  · exact block_11122
  · exact block_11123
  · exact block_11124
  · exact block_11125
  · exact block_11126
  · exact block_11127
  · exact block_11128
  · exact block_11129

end BFAsymptotic.ExactNode.CachedNode22
