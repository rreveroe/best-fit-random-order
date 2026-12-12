import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_140 : block 140 = true := by decide +kernel
private theorem block_141 : block 141 = true := by decide +kernel
private theorem block_142 : block 142 = true := by decide +kernel
private theorem block_143 : block 143 = true := by decide +kernel
private theorem block_144 : block 144 = true := by decide +kernel
private theorem block_145 : block 145 = true := by decide +kernel
private theorem block_146 : block 146 = true := by decide +kernel
private theorem block_147 : block 147 = true := by decide +kernel
private theorem block_148 : block 148 = true := by decide +kernel
private theorem block_149 : block 149 = true := by decide +kernel
private theorem block_150 : block 150 = true := by decide +kernel
private theorem block_151 : block 151 = true := by decide +kernel
private theorem block_152 : block 152 = true := by decide +kernel
private theorem block_153 : block 153 = true := by decide +kernel

theorem checked_S010 (b : ℕ) (hl : 140 ≤ b) (hh : b < 154) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 140 ∨ b = 141 ∨ b = 142 ∨ b = 143 ∨ b = 144 ∨ b = 145 ∨ b = 146 ∨ b = 147 ∨ b = 148 ∨ b = 149 ∨ b = 150 ∨ b = 151 ∨ b = 152 ∨ b = 153 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_140
  · exact block_141
  · exact block_142
  · exact block_143
  · exact block_144
  · exact block_145
  · exact block_146
  · exact block_147
  · exact block_148
  · exact block_149
  · exact block_150
  · exact block_151
  · exact block_152
  · exact block_153

end BFAsymptotic.ExactNode.CachedNode22
