import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_536 : block 536 = true := by decide +kernel
private theorem block_537 : block 537 = true := by decide +kernel
private theorem block_538 : block 538 = true := by decide +kernel
private theorem block_539 : block 539 = true := by decide +kernel
private theorem block_540 : block 540 = true := by decide +kernel
private theorem block_541 : block 541 = true := by decide +kernel
private theorem block_542 : block 542 = true := by decide +kernel
private theorem block_543 : block 543 = true := by decide +kernel

theorem checked_S067 (b : ℕ) (hl : 536 ≤ b) (hh : b < 544) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 536 ∨ b = 537 ∨ b = 538 ∨ b = 539 ∨ b = 540 ∨ b = 541 ∨ b = 542 ∨ b = 543 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_536
  · exact block_537
  · exact block_538
  · exact block_539
  · exact block_540
  · exact block_541
  · exact block_542
  · exact block_543

end BFAsymptotic.ExactNode.CachedNode10
