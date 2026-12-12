import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4368 : block 4368 = true := by decide +kernel
private theorem block_4369 : block 4369 = true := by decide +kernel
private theorem block_4370 : block 4370 = true := by decide +kernel
private theorem block_4371 : block 4371 = true := by decide +kernel
private theorem block_4372 : block 4372 = true := by decide +kernel
private theorem block_4373 : block 4373 = true := by decide +kernel
private theorem block_4374 : block 4374 = true := by decide +kernel
private theorem block_4375 : block 4375 = true := by decide +kernel
private theorem block_4376 : block 4376 = true := by decide +kernel
private theorem block_4377 : block 4377 = true := by decide +kernel
private theorem block_4378 : block 4378 = true := by decide +kernel
private theorem block_4379 : block 4379 = true := by decide +kernel
private theorem block_4380 : block 4380 = true := by decide +kernel
private theorem block_4381 : block 4381 = true := by decide +kernel

theorem checked_S312 (b : ℕ) (hl : 4368 ≤ b) (hh : b < 4382) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4368 ∨ b = 4369 ∨ b = 4370 ∨ b = 4371 ∨ b = 4372 ∨ b = 4373 ∨ b = 4374 ∨ b = 4375 ∨ b = 4376 ∨ b = 4377 ∨ b = 4378 ∨ b = 4379 ∨ b = 4380 ∨ b = 4381 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4368
  · exact block_4369
  · exact block_4370
  · exact block_4371
  · exact block_4372
  · exact block_4373
  · exact block_4374
  · exact block_4375
  · exact block_4376
  · exact block_4377
  · exact block_4378
  · exact block_4379
  · exact block_4380
  · exact block_4381

end BFAsymptotic.ExactNode.CachedNode22
