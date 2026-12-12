import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_360 : block 360 = true := by decide +kernel
private theorem block_361 : block 361 = true := by decide +kernel
private theorem block_362 : block 362 = true := by decide +kernel
private theorem block_363 : block 363 = true := by decide +kernel
private theorem block_364 : block 364 = true := by decide +kernel
private theorem block_365 : block 365 = true := by decide +kernel
private theorem block_366 : block 366 = true := by decide +kernel
private theorem block_367 : block 367 = true := by decide +kernel
private theorem block_368 : block 368 = true := by decide +kernel
private theorem block_369 : block 369 = true := by decide +kernel

theorem checked_S036 (b : ℕ) (hl : 360 ≤ b) (hh : b < 370) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 360 ∨ b = 361 ∨ b = 362 ∨ b = 363 ∨ b = 364 ∨ b = 365 ∨ b = 366 ∨ b = 367 ∨ b = 368 ∨ b = 369 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_360
  · exact block_361
  · exact block_362
  · exact block_363
  · exact block_364
  · exact block_365
  · exact block_366
  · exact block_367
  · exact block_368
  · exact block_369

end BFAsymptotic.ExactNode.CachedNode11
