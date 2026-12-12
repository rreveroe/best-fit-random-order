import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_322 : block 322 = true := by decide +kernel
private theorem block_323 : block 323 = true := by decide +kernel
private theorem block_324 : block 324 = true := by decide +kernel
private theorem block_325 : block 325 = true := by decide +kernel
private theorem block_326 : block 326 = true := by decide +kernel
private theorem block_327 : block 327 = true := by decide +kernel
private theorem block_328 : block 328 = true := by decide +kernel
private theorem block_329 : block 329 = true := by decide +kernel
private theorem block_330 : block 330 = true := by decide +kernel
private theorem block_331 : block 331 = true := by decide +kernel
private theorem block_332 : block 332 = true := by decide +kernel
private theorem block_333 : block 333 = true := by decide +kernel
private theorem block_334 : block 334 = true := by decide +kernel
private theorem block_335 : block 335 = true := by decide +kernel

theorem checked_S023 (b : ℕ) (hl : 322 ≤ b) (hh : b < 336) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 322 ∨ b = 323 ∨ b = 324 ∨ b = 325 ∨ b = 326 ∨ b = 327 ∨ b = 328 ∨ b = 329 ∨ b = 330 ∨ b = 331 ∨ b = 332 ∨ b = 333 ∨ b = 334 ∨ b = 335 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_322
  · exact block_323
  · exact block_324
  · exact block_325
  · exact block_326
  · exact block_327
  · exact block_328
  · exact block_329
  · exact block_330
  · exact block_331
  · exact block_332
  · exact block_333
  · exact block_334
  · exact block_335

end BFAsymptotic.ExactNode.CachedNode22
