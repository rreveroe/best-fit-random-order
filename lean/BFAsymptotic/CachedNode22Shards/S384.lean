import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5376 : block 5376 = true := by decide +kernel
private theorem block_5377 : block 5377 = true := by decide +kernel
private theorem block_5378 : block 5378 = true := by decide +kernel
private theorem block_5379 : block 5379 = true := by decide +kernel
private theorem block_5380 : block 5380 = true := by decide +kernel
private theorem block_5381 : block 5381 = true := by decide +kernel
private theorem block_5382 : block 5382 = true := by decide +kernel
private theorem block_5383 : block 5383 = true := by decide +kernel
private theorem block_5384 : block 5384 = true := by decide +kernel
private theorem block_5385 : block 5385 = true := by decide +kernel
private theorem block_5386 : block 5386 = true := by decide +kernel
private theorem block_5387 : block 5387 = true := by decide +kernel
private theorem block_5388 : block 5388 = true := by decide +kernel
private theorem block_5389 : block 5389 = true := by decide +kernel

theorem checked_S384 (b : ℕ) (hl : 5376 ≤ b) (hh : b < 5390) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5376 ∨ b = 5377 ∨ b = 5378 ∨ b = 5379 ∨ b = 5380 ∨ b = 5381 ∨ b = 5382 ∨ b = 5383 ∨ b = 5384 ∨ b = 5385 ∨ b = 5386 ∨ b = 5387 ∨ b = 5388 ∨ b = 5389 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5376
  · exact block_5377
  · exact block_5378
  · exact block_5379
  · exact block_5380
  · exact block_5381
  · exact block_5382
  · exact block_5383
  · exact block_5384
  · exact block_5385
  · exact block_5386
  · exact block_5387
  · exact block_5388
  · exact block_5389

end BFAsymptotic.ExactNode.CachedNode22
