import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_11382 : block 11382 = true := by decide +kernel
private theorem block_11383 : block 11383 = true := by decide +kernel
private theorem block_11384 : block 11384 = true := by decide +kernel
private theorem block_11385 : block 11385 = true := by decide +kernel
private theorem block_11386 : block 11386 = true := by decide +kernel
private theorem block_11387 : block 11387 = true := by decide +kernel
private theorem block_11388 : block 11388 = true := by decide +kernel
private theorem block_11389 : block 11389 = true := by decide +kernel
private theorem block_11390 : block 11390 = true := by decide +kernel
private theorem block_11391 : block 11391 = true := by decide +kernel
private theorem block_11392 : block 11392 = true := by decide +kernel
private theorem block_11393 : block 11393 = true := by decide +kernel
private theorem block_11394 : block 11394 = true := by decide +kernel
private theorem block_11395 : block 11395 = true := by decide +kernel

theorem checked_S813 (b : ℕ) (hl : 11382 ≤ b) (hh : b < 11396) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 11382 ∨ b = 11383 ∨ b = 11384 ∨ b = 11385 ∨ b = 11386 ∨ b = 11387 ∨ b = 11388 ∨ b = 11389 ∨ b = 11390 ∨ b = 11391 ∨ b = 11392 ∨ b = 11393 ∨ b = 11394 ∨ b = 11395 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_11382
  · exact block_11383
  · exact block_11384
  · exact block_11385
  · exact block_11386
  · exact block_11387
  · exact block_11388
  · exact block_11389
  · exact block_11390
  · exact block_11391
  · exact block_11392
  · exact block_11393
  · exact block_11394
  · exact block_11395

end BFAsymptotic.ExactNode.CachedNode22
