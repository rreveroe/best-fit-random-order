import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_280 : block 280 = true := by decide +kernel
private theorem block_281 : block 281 = true := by decide +kernel
private theorem block_282 : block 282 = true := by decide +kernel
private theorem block_283 : block 283 = true := by decide +kernel
private theorem block_284 : block 284 = true := by decide +kernel
private theorem block_285 : block 285 = true := by decide +kernel
private theorem block_286 : block 286 = true := by decide +kernel
private theorem block_287 : block 287 = true := by decide +kernel
private theorem block_288 : block 288 = true := by decide +kernel
private theorem block_289 : block 289 = true := by decide +kernel
private theorem block_290 : block 290 = true := by decide +kernel
private theorem block_291 : block 291 = true := by decide +kernel
private theorem block_292 : block 292 = true := by decide +kernel
private theorem block_293 : block 293 = true := by decide +kernel

theorem checked_S020 (b : ℕ) (hl : 280 ≤ b) (hh : b < 294) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 280 ∨ b = 281 ∨ b = 282 ∨ b = 283 ∨ b = 284 ∨ b = 285 ∨ b = 286 ∨ b = 287 ∨ b = 288 ∨ b = 289 ∨ b = 290 ∨ b = 291 ∨ b = 292 ∨ b = 293 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_280
  · exact block_281
  · exact block_282
  · exact block_283
  · exact block_284
  · exact block_285
  · exact block_286
  · exact block_287
  · exact block_288
  · exact block_289
  · exact block_290
  · exact block_291
  · exact block_292
  · exact block_293

end BFAsymptotic.ExactNode.CachedNode22
