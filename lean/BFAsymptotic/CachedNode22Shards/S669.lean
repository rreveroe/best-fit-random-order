import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9366 : block 9366 = true := by decide +kernel
private theorem block_9367 : block 9367 = true := by decide +kernel
private theorem block_9368 : block 9368 = true := by decide +kernel
private theorem block_9369 : block 9369 = true := by decide +kernel
private theorem block_9370 : block 9370 = true := by decide +kernel
private theorem block_9371 : block 9371 = true := by decide +kernel
private theorem block_9372 : block 9372 = true := by decide +kernel
private theorem block_9373 : block 9373 = true := by decide +kernel
private theorem block_9374 : block 9374 = true := by decide +kernel
private theorem block_9375 : block 9375 = true := by decide +kernel
private theorem block_9376 : block 9376 = true := by decide +kernel
private theorem block_9377 : block 9377 = true := by decide +kernel
private theorem block_9378 : block 9378 = true := by decide +kernel
private theorem block_9379 : block 9379 = true := by decide +kernel

theorem checked_S669 (b : ℕ) (hl : 9366 ≤ b) (hh : b < 9380) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9366 ∨ b = 9367 ∨ b = 9368 ∨ b = 9369 ∨ b = 9370 ∨ b = 9371 ∨ b = 9372 ∨ b = 9373 ∨ b = 9374 ∨ b = 9375 ∨ b = 9376 ∨ b = 9377 ∨ b = 9378 ∨ b = 9379 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9366
  · exact block_9367
  · exact block_9368
  · exact block_9369
  · exact block_9370
  · exact block_9371
  · exact block_9372
  · exact block_9373
  · exact block_9374
  · exact block_9375
  · exact block_9376
  · exact block_9377
  · exact block_9378
  · exact block_9379

end BFAsymptotic.ExactNode.CachedNode22
