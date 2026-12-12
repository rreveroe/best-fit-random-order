import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5110 : block 5110 = true := by decide +kernel
private theorem block_5111 : block 5111 = true := by decide +kernel
private theorem block_5112 : block 5112 = true := by decide +kernel
private theorem block_5113 : block 5113 = true := by decide +kernel
private theorem block_5114 : block 5114 = true := by decide +kernel
private theorem block_5115 : block 5115 = true := by decide +kernel
private theorem block_5116 : block 5116 = true := by decide +kernel
private theorem block_5117 : block 5117 = true := by decide +kernel
private theorem block_5118 : block 5118 = true := by decide +kernel
private theorem block_5119 : block 5119 = true := by decide +kernel
private theorem block_5120 : block 5120 = true := by decide +kernel
private theorem block_5121 : block 5121 = true := by decide +kernel
private theorem block_5122 : block 5122 = true := by decide +kernel
private theorem block_5123 : block 5123 = true := by decide +kernel

theorem checked_S365 (b : ℕ) (hl : 5110 ≤ b) (hh : b < 5124) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5110 ∨ b = 5111 ∨ b = 5112 ∨ b = 5113 ∨ b = 5114 ∨ b = 5115 ∨ b = 5116 ∨ b = 5117 ∨ b = 5118 ∨ b = 5119 ∨ b = 5120 ∨ b = 5121 ∨ b = 5122 ∨ b = 5123 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5110
  · exact block_5111
  · exact block_5112
  · exact block_5113
  · exact block_5114
  · exact block_5115
  · exact block_5116
  · exact block_5117
  · exact block_5118
  · exact block_5119
  · exact block_5120
  · exact block_5121
  · exact block_5122
  · exact block_5123

end BFAsymptotic.ExactNode.CachedNode22
