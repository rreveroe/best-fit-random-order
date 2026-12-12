import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5446 : block 5446 = true := by decide +kernel
private theorem block_5447 : block 5447 = true := by decide +kernel
private theorem block_5448 : block 5448 = true := by decide +kernel
private theorem block_5449 : block 5449 = true := by decide +kernel
private theorem block_5450 : block 5450 = true := by decide +kernel
private theorem block_5451 : block 5451 = true := by decide +kernel
private theorem block_5452 : block 5452 = true := by decide +kernel
private theorem block_5453 : block 5453 = true := by decide +kernel
private theorem block_5454 : block 5454 = true := by decide +kernel
private theorem block_5455 : block 5455 = true := by decide +kernel
private theorem block_5456 : block 5456 = true := by decide +kernel
private theorem block_5457 : block 5457 = true := by decide +kernel
private theorem block_5458 : block 5458 = true := by decide +kernel
private theorem block_5459 : block 5459 = true := by decide +kernel

theorem checked_S389 (b : ℕ) (hl : 5446 ≤ b) (hh : b < 5460) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5446 ∨ b = 5447 ∨ b = 5448 ∨ b = 5449 ∨ b = 5450 ∨ b = 5451 ∨ b = 5452 ∨ b = 5453 ∨ b = 5454 ∨ b = 5455 ∨ b = 5456 ∨ b = 5457 ∨ b = 5458 ∨ b = 5459 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5446
  · exact block_5447
  · exact block_5448
  · exact block_5449
  · exact block_5450
  · exact block_5451
  · exact block_5452
  · exact block_5453
  · exact block_5454
  · exact block_5455
  · exact block_5456
  · exact block_5457
  · exact block_5458
  · exact block_5459

end BFAsymptotic.ExactNode.CachedNode22
