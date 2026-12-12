import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_256 : block 256 = true := by decide +kernel
private theorem block_257 : block 257 = true := by decide +kernel
private theorem block_258 : block 258 = true := by decide +kernel
private theorem block_259 : block 259 = true := by decide +kernel
private theorem block_260 : block 260 = true := by decide +kernel
private theorem block_261 : block 261 = true := by decide +kernel
private theorem block_262 : block 262 = true := by decide +kernel
private theorem block_263 : block 263 = true := by decide +kernel

theorem checked_S032 (b : ℕ) (hl : 256 ≤ b) (hh : b < 264) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 256 ∨ b = 257 ∨ b = 258 ∨ b = 259 ∨ b = 260 ∨ b = 261 ∨ b = 262 ∨ b = 263 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_256
  · exact block_257
  · exact block_258
  · exact block_259
  · exact block_260
  · exact block_261
  · exact block_262
  · exact block_263

end BFAsymptotic.ExactNode.CachedNode10
