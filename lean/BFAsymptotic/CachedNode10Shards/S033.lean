import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_264 : block 264 = true := by decide +kernel
private theorem block_265 : block 265 = true := by decide +kernel
private theorem block_266 : block 266 = true := by decide +kernel
private theorem block_267 : block 267 = true := by decide +kernel
private theorem block_268 : block 268 = true := by decide +kernel
private theorem block_269 : block 269 = true := by decide +kernel
private theorem block_270 : block 270 = true := by decide +kernel
private theorem block_271 : block 271 = true := by decide +kernel

theorem checked_S033 (b : ℕ) (hl : 264 ≤ b) (hh : b < 272) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 264 ∨ b = 265 ∨ b = 266 ∨ b = 267 ∨ b = 268 ∨ b = 269 ∨ b = 270 ∨ b = 271 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_264
  · exact block_265
  · exact block_266
  · exact block_267
  · exact block_268
  · exact block_269
  · exact block_270
  · exact block_271

end BFAsymptotic.ExactNode.CachedNode10
