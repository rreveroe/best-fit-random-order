import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_184 : block 184 = true := by decide +kernel
private theorem block_185 : block 185 = true := by decide +kernel
private theorem block_186 : block 186 = true := by decide +kernel
private theorem block_187 : block 187 = true := by decide +kernel
private theorem block_188 : block 188 = true := by decide +kernel
private theorem block_189 : block 189 = true := by decide +kernel
private theorem block_190 : block 190 = true := by decide +kernel
private theorem block_191 : block 191 = true := by decide +kernel

theorem checked_S023 (b : ℕ) (hl : 184 ≤ b) (hh : b < 192) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 184 ∨ b = 185 ∨ b = 186 ∨ b = 187 ∨ b = 188 ∨ b = 189 ∨ b = 190 ∨ b = 191 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_184
  · exact block_185
  · exact block_186
  · exact block_187
  · exact block_188
  · exact block_189
  · exact block_190
  · exact block_191

end BFAsymptotic.ExactNode.CachedNode10
