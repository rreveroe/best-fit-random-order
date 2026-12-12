import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8372 : block 8372 = true := by decide +kernel
private theorem block_8373 : block 8373 = true := by decide +kernel
private theorem block_8374 : block 8374 = true := by decide +kernel
private theorem block_8375 : block 8375 = true := by decide +kernel
private theorem block_8376 : block 8376 = true := by decide +kernel
private theorem block_8377 : block 8377 = true := by decide +kernel
private theorem block_8378 : block 8378 = true := by decide +kernel
private theorem block_8379 : block 8379 = true := by decide +kernel
private theorem block_8380 : block 8380 = true := by decide +kernel
private theorem block_8381 : block 8381 = true := by decide +kernel
private theorem block_8382 : block 8382 = true := by decide +kernel
private theorem block_8383 : block 8383 = true := by decide +kernel
private theorem block_8384 : block 8384 = true := by decide +kernel
private theorem block_8385 : block 8385 = true := by decide +kernel

theorem checked_S598 (b : ℕ) (hl : 8372 ≤ b) (hh : b < 8386) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8372 ∨ b = 8373 ∨ b = 8374 ∨ b = 8375 ∨ b = 8376 ∨ b = 8377 ∨ b = 8378 ∨ b = 8379 ∨ b = 8380 ∨ b = 8381 ∨ b = 8382 ∨ b = 8383 ∨ b = 8384 ∨ b = 8385 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8372
  · exact block_8373
  · exact block_8374
  · exact block_8375
  · exact block_8376
  · exact block_8377
  · exact block_8378
  · exact block_8379
  · exact block_8380
  · exact block_8381
  · exact block_8382
  · exact block_8383
  · exact block_8384
  · exact block_8385

end BFAsymptotic.ExactNode.CachedNode22
