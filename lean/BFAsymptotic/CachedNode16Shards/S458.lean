import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4122 : block 4122 = true := by decide +kernel
private theorem block_4123 : block 4123 = true := by decide +kernel
private theorem block_4124 : block 4124 = true := by decide +kernel
private theorem block_4125 : block 4125 = true := by decide +kernel
private theorem block_4126 : block 4126 = true := by decide +kernel
private theorem block_4127 : block 4127 = true := by decide +kernel
private theorem block_4128 : block 4128 = true := by decide +kernel
private theorem block_4129 : block 4129 = true := by decide +kernel
private theorem block_4130 : block 4130 = true := by decide +kernel

theorem checked_S458 (b : ℕ) (hl : 4122 ≤ b) (hh : b < 4131) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4122 ∨ b = 4123 ∨ b = 4124 ∨ b = 4125 ∨ b = 4126 ∨ b = 4127 ∨ b = 4128 ∨ b = 4129 ∨ b = 4130 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4122
  · exact block_4123
  · exact block_4124
  · exact block_4125
  · exact block_4126
  · exact block_4127
  · exact block_4128
  · exact block_4129
  · exact block_4130

end BFAsymptotic.ExactNode.CachedNode16
