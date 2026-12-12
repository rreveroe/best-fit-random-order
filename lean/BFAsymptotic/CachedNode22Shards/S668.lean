import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9352 : block 9352 = true := by decide +kernel
private theorem block_9353 : block 9353 = true := by decide +kernel
private theorem block_9354 : block 9354 = true := by decide +kernel
private theorem block_9355 : block 9355 = true := by decide +kernel
private theorem block_9356 : block 9356 = true := by decide +kernel
private theorem block_9357 : block 9357 = true := by decide +kernel
private theorem block_9358 : block 9358 = true := by decide +kernel
private theorem block_9359 : block 9359 = true := by decide +kernel
private theorem block_9360 : block 9360 = true := by decide +kernel
private theorem block_9361 : block 9361 = true := by decide +kernel
private theorem block_9362 : block 9362 = true := by decide +kernel
private theorem block_9363 : block 9363 = true := by decide +kernel
private theorem block_9364 : block 9364 = true := by decide +kernel
private theorem block_9365 : block 9365 = true := by decide +kernel

theorem checked_S668 (b : ℕ) (hl : 9352 ≤ b) (hh : b < 9366) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9352 ∨ b = 9353 ∨ b = 9354 ∨ b = 9355 ∨ b = 9356 ∨ b = 9357 ∨ b = 9358 ∨ b = 9359 ∨ b = 9360 ∨ b = 9361 ∨ b = 9362 ∨ b = 9363 ∨ b = 9364 ∨ b = 9365 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9352
  · exact block_9353
  · exact block_9354
  · exact block_9355
  · exact block_9356
  · exact block_9357
  · exact block_9358
  · exact block_9359
  · exact block_9360
  · exact block_9361
  · exact block_9362
  · exact block_9363
  · exact block_9364
  · exact block_9365

end BFAsymptotic.ExactNode.CachedNode22
