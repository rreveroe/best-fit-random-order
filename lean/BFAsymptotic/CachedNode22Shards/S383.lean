import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5362 : block 5362 = true := by decide +kernel
private theorem block_5363 : block 5363 = true := by decide +kernel
private theorem block_5364 : block 5364 = true := by decide +kernel
private theorem block_5365 : block 5365 = true := by decide +kernel
private theorem block_5366 : block 5366 = true := by decide +kernel
private theorem block_5367 : block 5367 = true := by decide +kernel
private theorem block_5368 : block 5368 = true := by decide +kernel
private theorem block_5369 : block 5369 = true := by decide +kernel
private theorem block_5370 : block 5370 = true := by decide +kernel
private theorem block_5371 : block 5371 = true := by decide +kernel
private theorem block_5372 : block 5372 = true := by decide +kernel
private theorem block_5373 : block 5373 = true := by decide +kernel
private theorem block_5374 : block 5374 = true := by decide +kernel
private theorem block_5375 : block 5375 = true := by decide +kernel

theorem checked_S383 (b : ℕ) (hl : 5362 ≤ b) (hh : b < 5376) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5362 ∨ b = 5363 ∨ b = 5364 ∨ b = 5365 ∨ b = 5366 ∨ b = 5367 ∨ b = 5368 ∨ b = 5369 ∨ b = 5370 ∨ b = 5371 ∨ b = 5372 ∨ b = 5373 ∨ b = 5374 ∨ b = 5375 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5362
  · exact block_5363
  · exact block_5364
  · exact block_5365
  · exact block_5366
  · exact block_5367
  · exact block_5368
  · exact block_5369
  · exact block_5370
  · exact block_5371
  · exact block_5372
  · exact block_5373
  · exact block_5374
  · exact block_5375

end BFAsymptotic.ExactNode.CachedNode22
