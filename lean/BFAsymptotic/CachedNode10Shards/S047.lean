import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_376 : block 376 = true := by decide +kernel
private theorem block_377 : block 377 = true := by decide +kernel
private theorem block_378 : block 378 = true := by decide +kernel
private theorem block_379 : block 379 = true := by decide +kernel
private theorem block_380 : block 380 = true := by decide +kernel
private theorem block_381 : block 381 = true := by decide +kernel
private theorem block_382 : block 382 = true := by decide +kernel
private theorem block_383 : block 383 = true := by decide +kernel

theorem checked_S047 (b : ℕ) (hl : 376 ≤ b) (hh : b < 384) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 376 ∨ b = 377 ∨ b = 378 ∨ b = 379 ∨ b = 380 ∨ b = 381 ∨ b = 382 ∨ b = 383 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_376
  · exact block_377
  · exact block_378
  · exact block_379
  · exact block_380
  · exact block_381
  · exact block_382
  · exact block_383

end BFAsymptotic.ExactNode.CachedNode10
