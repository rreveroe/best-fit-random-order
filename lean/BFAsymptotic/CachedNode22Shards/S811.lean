import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_11354 : block 11354 = true := by decide +kernel
private theorem block_11355 : block 11355 = true := by decide +kernel
private theorem block_11356 : block 11356 = true := by decide +kernel
private theorem block_11357 : block 11357 = true := by decide +kernel
private theorem block_11358 : block 11358 = true := by decide +kernel
private theorem block_11359 : block 11359 = true := by decide +kernel
private theorem block_11360 : block 11360 = true := by decide +kernel
private theorem block_11361 : block 11361 = true := by decide +kernel
private theorem block_11362 : block 11362 = true := by decide +kernel
private theorem block_11363 : block 11363 = true := by decide +kernel
private theorem block_11364 : block 11364 = true := by decide +kernel
private theorem block_11365 : block 11365 = true := by decide +kernel
private theorem block_11366 : block 11366 = true := by decide +kernel
private theorem block_11367 : block 11367 = true := by decide +kernel

theorem checked_S811 (b : ℕ) (hl : 11354 ≤ b) (hh : b < 11368) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 11354 ∨ b = 11355 ∨ b = 11356 ∨ b = 11357 ∨ b = 11358 ∨ b = 11359 ∨ b = 11360 ∨ b = 11361 ∨ b = 11362 ∨ b = 11363 ∨ b = 11364 ∨ b = 11365 ∨ b = 11366 ∨ b = 11367 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_11354
  · exact block_11355
  · exact block_11356
  · exact block_11357
  · exact block_11358
  · exact block_11359
  · exact block_11360
  · exact block_11361
  · exact block_11362
  · exact block_11363
  · exact block_11364
  · exact block_11365
  · exact block_11366
  · exact block_11367

end BFAsymptotic.ExactNode.CachedNode22
