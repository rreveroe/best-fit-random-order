import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4116 : block 4116 = true := by decide +kernel
private theorem block_4117 : block 4117 = true := by decide +kernel
private theorem block_4118 : block 4118 = true := by decide +kernel
private theorem block_4119 : block 4119 = true := by decide +kernel
private theorem block_4120 : block 4120 = true := by decide +kernel
private theorem block_4121 : block 4121 = true := by decide +kernel
private theorem block_4122 : block 4122 = true := by decide +kernel
private theorem block_4123 : block 4123 = true := by decide +kernel
private theorem block_4124 : block 4124 = true := by decide +kernel
private theorem block_4125 : block 4125 = true := by decide +kernel
private theorem block_4126 : block 4126 = true := by decide +kernel
private theorem block_4127 : block 4127 = true := by decide +kernel
private theorem block_4128 : block 4128 = true := by decide +kernel
private theorem block_4129 : block 4129 = true := by decide +kernel

theorem checked_S294 (b : ℕ) (hl : 4116 ≤ b) (hh : b < 4130) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4116 ∨ b = 4117 ∨ b = 4118 ∨ b = 4119 ∨ b = 4120 ∨ b = 4121 ∨ b = 4122 ∨ b = 4123 ∨ b = 4124 ∨ b = 4125 ∨ b = 4126 ∨ b = 4127 ∨ b = 4128 ∨ b = 4129 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4116
  · exact block_4117
  · exact block_4118
  · exact block_4119
  · exact block_4120
  · exact block_4121
  · exact block_4122
  · exact block_4123
  · exact block_4124
  · exact block_4125
  · exact block_4126
  · exact block_4127
  · exact block_4128
  · exact block_4129

end BFAsymptotic.ExactNode.CachedNode22
