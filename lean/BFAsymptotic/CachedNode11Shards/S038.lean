import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_380 : block 380 = true := by decide +kernel
private theorem block_381 : block 381 = true := by decide +kernel
private theorem block_382 : block 382 = true := by decide +kernel
private theorem block_383 : block 383 = true := by decide +kernel
private theorem block_384 : block 384 = true := by decide +kernel
private theorem block_385 : block 385 = true := by decide +kernel
private theorem block_386 : block 386 = true := by decide +kernel
private theorem block_387 : block 387 = true := by decide +kernel
private theorem block_388 : block 388 = true := by decide +kernel
private theorem block_389 : block 389 = true := by decide +kernel

theorem checked_S038 (b : ℕ) (hl : 380 ≤ b) (hh : b < 390) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 380 ∨ b = 381 ∨ b = 382 ∨ b = 383 ∨ b = 384 ∨ b = 385 ∨ b = 386 ∨ b = 387 ∨ b = 388 ∨ b = 389 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_380
  · exact block_381
  · exact block_382
  · exact block_383
  · exact block_384
  · exact block_385
  · exact block_386
  · exact block_387
  · exact block_388
  · exact block_389

end BFAsymptotic.ExactNode.CachedNode11
