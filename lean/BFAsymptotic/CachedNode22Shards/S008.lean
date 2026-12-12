import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_112 : block 112 = true := by decide +kernel
private theorem block_113 : block 113 = true := by decide +kernel
private theorem block_114 : block 114 = true := by decide +kernel
private theorem block_115 : block 115 = true := by decide +kernel
private theorem block_116 : block 116 = true := by decide +kernel
private theorem block_117 : block 117 = true := by decide +kernel
private theorem block_118 : block 118 = true := by decide +kernel
private theorem block_119 : block 119 = true := by decide +kernel
private theorem block_120 : block 120 = true := by decide +kernel
private theorem block_121 : block 121 = true := by decide +kernel
private theorem block_122 : block 122 = true := by decide +kernel
private theorem block_123 : block 123 = true := by decide +kernel
private theorem block_124 : block 124 = true := by decide +kernel
private theorem block_125 : block 125 = true := by decide +kernel

theorem checked_S008 (b : ℕ) (hl : 112 ≤ b) (hh : b < 126) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 112 ∨ b = 113 ∨ b = 114 ∨ b = 115 ∨ b = 116 ∨ b = 117 ∨ b = 118 ∨ b = 119 ∨ b = 120 ∨ b = 121 ∨ b = 122 ∨ b = 123 ∨ b = 124 ∨ b = 125 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_112
  · exact block_113
  · exact block_114
  · exact block_115
  · exact block_116
  · exact block_117
  · exact block_118
  · exact block_119
  · exact block_120
  · exact block_121
  · exact block_122
  · exact block_123
  · exact block_124
  · exact block_125

end BFAsymptotic.ExactNode.CachedNode22
