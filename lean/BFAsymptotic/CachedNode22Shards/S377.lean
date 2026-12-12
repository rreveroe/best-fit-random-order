import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5278 : block 5278 = true := by decide +kernel
private theorem block_5279 : block 5279 = true := by decide +kernel
private theorem block_5280 : block 5280 = true := by decide +kernel
private theorem block_5281 : block 5281 = true := by decide +kernel
private theorem block_5282 : block 5282 = true := by decide +kernel
private theorem block_5283 : block 5283 = true := by decide +kernel
private theorem block_5284 : block 5284 = true := by decide +kernel
private theorem block_5285 : block 5285 = true := by decide +kernel
private theorem block_5286 : block 5286 = true := by decide +kernel
private theorem block_5287 : block 5287 = true := by decide +kernel
private theorem block_5288 : block 5288 = true := by decide +kernel
private theorem block_5289 : block 5289 = true := by decide +kernel
private theorem block_5290 : block 5290 = true := by decide +kernel
private theorem block_5291 : block 5291 = true := by decide +kernel

theorem checked_S377 (b : ℕ) (hl : 5278 ≤ b) (hh : b < 5292) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5278 ∨ b = 5279 ∨ b = 5280 ∨ b = 5281 ∨ b = 5282 ∨ b = 5283 ∨ b = 5284 ∨ b = 5285 ∨ b = 5286 ∨ b = 5287 ∨ b = 5288 ∨ b = 5289 ∨ b = 5290 ∨ b = 5291 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5278
  · exact block_5279
  · exact block_5280
  · exact block_5281
  · exact block_5282
  · exact block_5283
  · exact block_5284
  · exact block_5285
  · exact block_5286
  · exact block_5287
  · exact block_5288
  · exact block_5289
  · exact block_5290
  · exact block_5291

end BFAsymptotic.ExactNode.CachedNode22
