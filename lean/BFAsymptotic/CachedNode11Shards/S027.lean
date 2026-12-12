import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_270 : block 270 = true := by decide +kernel
private theorem block_271 : block 271 = true := by decide +kernel
private theorem block_272 : block 272 = true := by decide +kernel
private theorem block_273 : block 273 = true := by decide +kernel
private theorem block_274 : block 274 = true := by decide +kernel
private theorem block_275 : block 275 = true := by decide +kernel
private theorem block_276 : block 276 = true := by decide +kernel
private theorem block_277 : block 277 = true := by decide +kernel
private theorem block_278 : block 278 = true := by decide +kernel
private theorem block_279 : block 279 = true := by decide +kernel

theorem checked_S027 (b : ℕ) (hl : 270 ≤ b) (hh : b < 280) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 270 ∨ b = 271 ∨ b = 272 ∨ b = 273 ∨ b = 274 ∨ b = 275 ∨ b = 276 ∨ b = 277 ∨ b = 278 ∨ b = 279 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_270
  · exact block_271
  · exact block_272
  · exact block_273
  · exact block_274
  · exact block_275
  · exact block_276
  · exact block_277
  · exact block_278
  · exact block_279

end BFAsymptotic.ExactNode.CachedNode11
