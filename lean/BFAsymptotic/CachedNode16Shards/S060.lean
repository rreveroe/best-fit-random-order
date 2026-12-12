import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_540 : block 540 = true := by decide +kernel
private theorem block_541 : block 541 = true := by decide +kernel
private theorem block_542 : block 542 = true := by decide +kernel
private theorem block_543 : block 543 = true := by decide +kernel
private theorem block_544 : block 544 = true := by decide +kernel
private theorem block_545 : block 545 = true := by decide +kernel
private theorem block_546 : block 546 = true := by decide +kernel
private theorem block_547 : block 547 = true := by decide +kernel
private theorem block_548 : block 548 = true := by decide +kernel

theorem checked_S060 (b : ℕ) (hl : 540 ≤ b) (hh : b < 549) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 540 ∨ b = 541 ∨ b = 542 ∨ b = 543 ∨ b = 544 ∨ b = 545 ∨ b = 546 ∨ b = 547 ∨ b = 548 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_540
  · exact block_541
  · exact block_542
  · exact block_543
  · exact block_544
  · exact block_545
  · exact block_546
  · exact block_547
  · exact block_548

end BFAsymptotic.ExactNode.CachedNode16
