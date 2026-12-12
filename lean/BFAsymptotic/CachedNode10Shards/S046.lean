import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_368 : block 368 = true := by decide +kernel
private theorem block_369 : block 369 = true := by decide +kernel
private theorem block_370 : block 370 = true := by decide +kernel
private theorem block_371 : block 371 = true := by decide +kernel
private theorem block_372 : block 372 = true := by decide +kernel
private theorem block_373 : block 373 = true := by decide +kernel
private theorem block_374 : block 374 = true := by decide +kernel
private theorem block_375 : block 375 = true := by decide +kernel

theorem checked_S046 (b : ℕ) (hl : 368 ≤ b) (hh : b < 376) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 368 ∨ b = 369 ∨ b = 370 ∨ b = 371 ∨ b = 372 ∨ b = 373 ∨ b = 374 ∨ b = 375 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_368
  · exact block_369
  · exact block_370
  · exact block_371
  · exact block_372
  · exact block_373
  · exact block_374
  · exact block_375

end BFAsymptotic.ExactNode.CachedNode10
