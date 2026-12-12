import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_350 : block 350 = true := by decide +kernel
private theorem block_351 : block 351 = true := by decide +kernel
private theorem block_352 : block 352 = true := by decide +kernel
private theorem block_353 : block 353 = true := by decide +kernel
private theorem block_354 : block 354 = true := by decide +kernel
private theorem block_355 : block 355 = true := by decide +kernel
private theorem block_356 : block 356 = true := by decide +kernel
private theorem block_357 : block 357 = true := by decide +kernel
private theorem block_358 : block 358 = true := by decide +kernel
private theorem block_359 : block 359 = true := by decide +kernel
private theorem block_360 : block 360 = true := by decide +kernel
private theorem block_361 : block 361 = true := by decide +kernel
private theorem block_362 : block 362 = true := by decide +kernel
private theorem block_363 : block 363 = true := by decide +kernel

theorem checked_S025 (b : ℕ) (hl : 350 ≤ b) (hh : b < 364) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 350 ∨ b = 351 ∨ b = 352 ∨ b = 353 ∨ b = 354 ∨ b = 355 ∨ b = 356 ∨ b = 357 ∨ b = 358 ∨ b = 359 ∨ b = 360 ∨ b = 361 ∨ b = 362 ∨ b = 363 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_350
  · exact block_351
  · exact block_352
  · exact block_353
  · exact block_354
  · exact block_355
  · exact block_356
  · exact block_357
  · exact block_358
  · exact block_359
  · exact block_360
  · exact block_361
  · exact block_362
  · exact block_363

end BFAsymptotic.ExactNode.CachedNode22
