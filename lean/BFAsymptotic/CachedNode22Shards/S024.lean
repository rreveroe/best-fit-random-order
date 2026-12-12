import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_336 : block 336 = true := by decide +kernel
private theorem block_337 : block 337 = true := by decide +kernel
private theorem block_338 : block 338 = true := by decide +kernel
private theorem block_339 : block 339 = true := by decide +kernel
private theorem block_340 : block 340 = true := by decide +kernel
private theorem block_341 : block 341 = true := by decide +kernel
private theorem block_342 : block 342 = true := by decide +kernel
private theorem block_343 : block 343 = true := by decide +kernel
private theorem block_344 : block 344 = true := by decide +kernel
private theorem block_345 : block 345 = true := by decide +kernel
private theorem block_346 : block 346 = true := by decide +kernel
private theorem block_347 : block 347 = true := by decide +kernel
private theorem block_348 : block 348 = true := by decide +kernel
private theorem block_349 : block 349 = true := by decide +kernel

theorem checked_S024 (b : ℕ) (hl : 336 ≤ b) (hh : b < 350) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 336 ∨ b = 337 ∨ b = 338 ∨ b = 339 ∨ b = 340 ∨ b = 341 ∨ b = 342 ∨ b = 343 ∨ b = 344 ∨ b = 345 ∨ b = 346 ∨ b = 347 ∨ b = 348 ∨ b = 349 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_336
  · exact block_337
  · exact block_338
  · exact block_339
  · exact block_340
  · exact block_341
  · exact block_342
  · exact block_343
  · exact block_344
  · exact block_345
  · exact block_346
  · exact block_347
  · exact block_348
  · exact block_349

end BFAsymptotic.ExactNode.CachedNode22
