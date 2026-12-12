import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_370 : block 370 = true := by decide +kernel
private theorem block_371 : block 371 = true := by decide +kernel
private theorem block_372 : block 372 = true := by decide +kernel
private theorem block_373 : block 373 = true := by decide +kernel
private theorem block_374 : block 374 = true := by decide +kernel
private theorem block_375 : block 375 = true := by decide +kernel
private theorem block_376 : block 376 = true := by decide +kernel
private theorem block_377 : block 377 = true := by decide +kernel
private theorem block_378 : block 378 = true := by decide +kernel
private theorem block_379 : block 379 = true := by decide +kernel

theorem checked_S037 (b : ℕ) (hl : 370 ≤ b) (hh : b < 380) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 370 ∨ b = 371 ∨ b = 372 ∨ b = 373 ∨ b = 374 ∨ b = 375 ∨ b = 376 ∨ b = 377 ∨ b = 378 ∨ b = 379 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_370
  · exact block_371
  · exact block_372
  · exact block_373
  · exact block_374
  · exact block_375
  · exact block_376
  · exact block_377
  · exact block_378
  · exact block_379

end BFAsymptotic.ExactNode.CachedNode12
