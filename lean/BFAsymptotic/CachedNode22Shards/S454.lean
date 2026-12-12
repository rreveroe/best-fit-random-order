import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6356 : block 6356 = true := by decide +kernel
private theorem block_6357 : block 6357 = true := by decide +kernel
private theorem block_6358 : block 6358 = true := by decide +kernel
private theorem block_6359 : block 6359 = true := by decide +kernel
private theorem block_6360 : block 6360 = true := by decide +kernel
private theorem block_6361 : block 6361 = true := by decide +kernel
private theorem block_6362 : block 6362 = true := by decide +kernel
private theorem block_6363 : block 6363 = true := by decide +kernel
private theorem block_6364 : block 6364 = true := by decide +kernel
private theorem block_6365 : block 6365 = true := by decide +kernel
private theorem block_6366 : block 6366 = true := by decide +kernel
private theorem block_6367 : block 6367 = true := by decide +kernel
private theorem block_6368 : block 6368 = true := by decide +kernel
private theorem block_6369 : block 6369 = true := by decide +kernel

theorem checked_S454 (b : ℕ) (hl : 6356 ≤ b) (hh : b < 6370) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6356 ∨ b = 6357 ∨ b = 6358 ∨ b = 6359 ∨ b = 6360 ∨ b = 6361 ∨ b = 6362 ∨ b = 6363 ∨ b = 6364 ∨ b = 6365 ∨ b = 6366 ∨ b = 6367 ∨ b = 6368 ∨ b = 6369 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6356
  · exact block_6357
  · exact block_6358
  · exact block_6359
  · exact block_6360
  · exact block_6361
  · exact block_6362
  · exact block_6363
  · exact block_6364
  · exact block_6365
  · exact block_6366
  · exact block_6367
  · exact block_6368
  · exact block_6369

end BFAsymptotic.ExactNode.CachedNode22
