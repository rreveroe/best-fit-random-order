import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_176 : block 176 = true := by decide +kernel
private theorem block_177 : block 177 = true := by decide +kernel
private theorem block_178 : block 178 = true := by decide +kernel
private theorem block_179 : block 179 = true := by decide +kernel
private theorem block_180 : block 180 = true := by decide +kernel
private theorem block_181 : block 181 = true := by decide +kernel
private theorem block_182 : block 182 = true := by decide +kernel
private theorem block_183 : block 183 = true := by decide +kernel

theorem checked_S022 (b : ℕ) (hl : 176 ≤ b) (hh : b < 184) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 176 ∨ b = 177 ∨ b = 178 ∨ b = 179 ∨ b = 180 ∨ b = 181 ∨ b = 182 ∨ b = 183 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_176
  · exact block_177
  · exact block_178
  · exact block_179
  · exact block_180
  · exact block_181
  · exact block_182
  · exact block_183

end BFAsymptotic.ExactNode.CachedNode10
