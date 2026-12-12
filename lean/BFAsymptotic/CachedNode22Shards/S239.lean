import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3346 : block 3346 = true := by decide +kernel
private theorem block_3347 : block 3347 = true := by decide +kernel
private theorem block_3348 : block 3348 = true := by decide +kernel
private theorem block_3349 : block 3349 = true := by decide +kernel
private theorem block_3350 : block 3350 = true := by decide +kernel
private theorem block_3351 : block 3351 = true := by decide +kernel
private theorem block_3352 : block 3352 = true := by decide +kernel
private theorem block_3353 : block 3353 = true := by decide +kernel
private theorem block_3354 : block 3354 = true := by decide +kernel
private theorem block_3355 : block 3355 = true := by decide +kernel
private theorem block_3356 : block 3356 = true := by decide +kernel
private theorem block_3357 : block 3357 = true := by decide +kernel
private theorem block_3358 : block 3358 = true := by decide +kernel
private theorem block_3359 : block 3359 = true := by decide +kernel

theorem checked_S239 (b : ℕ) (hl : 3346 ≤ b) (hh : b < 3360) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3346 ∨ b = 3347 ∨ b = 3348 ∨ b = 3349 ∨ b = 3350 ∨ b = 3351 ∨ b = 3352 ∨ b = 3353 ∨ b = 3354 ∨ b = 3355 ∨ b = 3356 ∨ b = 3357 ∨ b = 3358 ∨ b = 3359 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3346
  · exact block_3347
  · exact block_3348
  · exact block_3349
  · exact block_3350
  · exact block_3351
  · exact block_3352
  · exact block_3353
  · exact block_3354
  · exact block_3355
  · exact block_3356
  · exact block_3357
  · exact block_3358
  · exact block_3359

end BFAsymptotic.ExactNode.CachedNode22
