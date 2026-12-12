import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_288 : block 288 = true := by decide +kernel
private theorem block_289 : block 289 = true := by decide +kernel
private theorem block_290 : block 290 = true := by decide +kernel
private theorem block_291 : block 291 = true := by decide +kernel
private theorem block_292 : block 292 = true := by decide +kernel
private theorem block_293 : block 293 = true := by decide +kernel
private theorem block_294 : block 294 = true := by decide +kernel
private theorem block_295 : block 295 = true := by decide +kernel
private theorem block_296 : block 296 = true := by decide +kernel

theorem checked_S032 (b : ℕ) (hl : 288 ≤ b) (hh : b < 297) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 288 ∨ b = 289 ∨ b = 290 ∨ b = 291 ∨ b = 292 ∨ b = 293 ∨ b = 294 ∨ b = 295 ∨ b = 296 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_288
  · exact block_289
  · exact block_290
  · exact block_291
  · exact block_292
  · exact block_293
  · exact block_294
  · exact block_295
  · exact block_296

end BFAsymptotic.ExactNode.CachedNode16
