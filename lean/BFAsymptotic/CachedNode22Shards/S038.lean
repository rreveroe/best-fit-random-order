import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_532 : block 532 = true := by decide +kernel
private theorem block_533 : block 533 = true := by decide +kernel
private theorem block_534 : block 534 = true := by decide +kernel
private theorem block_535 : block 535 = true := by decide +kernel
private theorem block_536 : block 536 = true := by decide +kernel
private theorem block_537 : block 537 = true := by decide +kernel
private theorem block_538 : block 538 = true := by decide +kernel
private theorem block_539 : block 539 = true := by decide +kernel
private theorem block_540 : block 540 = true := by decide +kernel
private theorem block_541 : block 541 = true := by decide +kernel
private theorem block_542 : block 542 = true := by decide +kernel
private theorem block_543 : block 543 = true := by decide +kernel
private theorem block_544 : block 544 = true := by decide +kernel
private theorem block_545 : block 545 = true := by decide +kernel

theorem checked_S038 (b : ℕ) (hl : 532 ≤ b) (hh : b < 546) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 532 ∨ b = 533 ∨ b = 534 ∨ b = 535 ∨ b = 536 ∨ b = 537 ∨ b = 538 ∨ b = 539 ∨ b = 540 ∨ b = 541 ∨ b = 542 ∨ b = 543 ∨ b = 544 ∨ b = 545 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_532
  · exact block_533
  · exact block_534
  · exact block_535
  · exact block_536
  · exact block_537
  · exact block_538
  · exact block_539
  · exact block_540
  · exact block_541
  · exact block_542
  · exact block_543
  · exact block_544
  · exact block_545

end BFAsymptotic.ExactNode.CachedNode22
