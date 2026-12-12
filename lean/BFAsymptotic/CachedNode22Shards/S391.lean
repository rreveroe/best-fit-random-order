import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5474 : block 5474 = true := by decide +kernel
private theorem block_5475 : block 5475 = true := by decide +kernel
private theorem block_5476 : block 5476 = true := by decide +kernel
private theorem block_5477 : block 5477 = true := by decide +kernel
private theorem block_5478 : block 5478 = true := by decide +kernel
private theorem block_5479 : block 5479 = true := by decide +kernel
private theorem block_5480 : block 5480 = true := by decide +kernel
private theorem block_5481 : block 5481 = true := by decide +kernel
private theorem block_5482 : block 5482 = true := by decide +kernel
private theorem block_5483 : block 5483 = true := by decide +kernel
private theorem block_5484 : block 5484 = true := by decide +kernel
private theorem block_5485 : block 5485 = true := by decide +kernel
private theorem block_5486 : block 5486 = true := by decide +kernel
private theorem block_5487 : block 5487 = true := by decide +kernel

theorem checked_S391 (b : ℕ) (hl : 5474 ≤ b) (hh : b < 5488) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5474 ∨ b = 5475 ∨ b = 5476 ∨ b = 5477 ∨ b = 5478 ∨ b = 5479 ∨ b = 5480 ∨ b = 5481 ∨ b = 5482 ∨ b = 5483 ∨ b = 5484 ∨ b = 5485 ∨ b = 5486 ∨ b = 5487 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5474
  · exact block_5475
  · exact block_5476
  · exact block_5477
  · exact block_5478
  · exact block_5479
  · exact block_5480
  · exact block_5481
  · exact block_5482
  · exact block_5483
  · exact block_5484
  · exact block_5485
  · exact block_5486
  · exact block_5487

end BFAsymptotic.ExactNode.CachedNode22
