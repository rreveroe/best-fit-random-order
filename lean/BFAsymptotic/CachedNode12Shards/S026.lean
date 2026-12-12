import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_260 : block 260 = true := by decide +kernel
private theorem block_261 : block 261 = true := by decide +kernel
private theorem block_262 : block 262 = true := by decide +kernel
private theorem block_263 : block 263 = true := by decide +kernel
private theorem block_264 : block 264 = true := by decide +kernel
private theorem block_265 : block 265 = true := by decide +kernel
private theorem block_266 : block 266 = true := by decide +kernel
private theorem block_267 : block 267 = true := by decide +kernel
private theorem block_268 : block 268 = true := by decide +kernel
private theorem block_269 : block 269 = true := by decide +kernel

theorem checked_S026 (b : ℕ) (hl : 260 ≤ b) (hh : b < 270) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 260 ∨ b = 261 ∨ b = 262 ∨ b = 263 ∨ b = 264 ∨ b = 265 ∨ b = 266 ∨ b = 267 ∨ b = 268 ∨ b = 269 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_260
  · exact block_261
  · exact block_262
  · exact block_263
  · exact block_264
  · exact block_265
  · exact block_266
  · exact block_267
  · exact block_268
  · exact block_269

end BFAsymptotic.ExactNode.CachedNode12
