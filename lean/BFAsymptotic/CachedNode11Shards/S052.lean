import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_520 : block 520 = true := by decide +kernel
private theorem block_521 : block 521 = true := by decide +kernel
private theorem block_522 : block 522 = true := by decide +kernel
private theorem block_523 : block 523 = true := by decide +kernel
private theorem block_524 : block 524 = true := by decide +kernel
private theorem block_525 : block 525 = true := by decide +kernel
private theorem block_526 : block 526 = true := by decide +kernel
private theorem block_527 : block 527 = true := by decide +kernel
private theorem block_528 : block 528 = true := by decide +kernel
private theorem block_529 : block 529 = true := by decide +kernel

theorem checked_S052 (b : ℕ) (hl : 520 ≤ b) (hh : b < 530) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 520 ∨ b = 521 ∨ b = 522 ∨ b = 523 ∨ b = 524 ∨ b = 525 ∨ b = 526 ∨ b = 527 ∨ b = 528 ∨ b = 529 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_520
  · exact block_521
  · exact block_522
  · exact block_523
  · exact block_524
  · exact block_525
  · exact block_526
  · exact block_527
  · exact block_528
  · exact block_529

end BFAsymptotic.ExactNode.CachedNode11
