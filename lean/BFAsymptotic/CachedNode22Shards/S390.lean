import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5460 : block 5460 = true := by decide +kernel
private theorem block_5461 : block 5461 = true := by decide +kernel
private theorem block_5462 : block 5462 = true := by decide +kernel
private theorem block_5463 : block 5463 = true := by decide +kernel
private theorem block_5464 : block 5464 = true := by decide +kernel
private theorem block_5465 : block 5465 = true := by decide +kernel
private theorem block_5466 : block 5466 = true := by decide +kernel
private theorem block_5467 : block 5467 = true := by decide +kernel
private theorem block_5468 : block 5468 = true := by decide +kernel
private theorem block_5469 : block 5469 = true := by decide +kernel
private theorem block_5470 : block 5470 = true := by decide +kernel
private theorem block_5471 : block 5471 = true := by decide +kernel
private theorem block_5472 : block 5472 = true := by decide +kernel
private theorem block_5473 : block 5473 = true := by decide +kernel

theorem checked_S390 (b : ℕ) (hl : 5460 ≤ b) (hh : b < 5474) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5460 ∨ b = 5461 ∨ b = 5462 ∨ b = 5463 ∨ b = 5464 ∨ b = 5465 ∨ b = 5466 ∨ b = 5467 ∨ b = 5468 ∨ b = 5469 ∨ b = 5470 ∨ b = 5471 ∨ b = 5472 ∨ b = 5473 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5460
  · exact block_5461
  · exact block_5462
  · exact block_5463
  · exact block_5464
  · exact block_5465
  · exact block_5466
  · exact block_5467
  · exact block_5468
  · exact block_5469
  · exact block_5470
  · exact block_5471
  · exact block_5472
  · exact block_5473

end BFAsymptotic.ExactNode.CachedNode22
