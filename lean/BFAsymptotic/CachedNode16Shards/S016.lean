import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_144 : block 144 = true := by decide +kernel
private theorem block_145 : block 145 = true := by decide +kernel
private theorem block_146 : block 146 = true := by decide +kernel
private theorem block_147 : block 147 = true := by decide +kernel
private theorem block_148 : block 148 = true := by decide +kernel
private theorem block_149 : block 149 = true := by decide +kernel
private theorem block_150 : block 150 = true := by decide +kernel
private theorem block_151 : block 151 = true := by decide +kernel
private theorem block_152 : block 152 = true := by decide +kernel

theorem checked_S016 (b : ℕ) (hl : 144 ≤ b) (hh : b < 153) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 144 ∨ b = 145 ∨ b = 146 ∨ b = 147 ∨ b = 148 ∨ b = 149 ∨ b = 150 ∨ b = 151 ∨ b = 152 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_144
  · exact block_145
  · exact block_146
  · exact block_147
  · exact block_148
  · exact block_149
  · exact block_150
  · exact block_151
  · exact block_152

end BFAsymptotic.ExactNode.CachedNode16
