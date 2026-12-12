import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_528 : block 528 = true := by decide +kernel
private theorem block_529 : block 529 = true := by decide +kernel
private theorem block_530 : block 530 = true := by decide +kernel
private theorem block_531 : block 531 = true := by decide +kernel
private theorem block_532 : block 532 = true := by decide +kernel
private theorem block_533 : block 533 = true := by decide +kernel
private theorem block_534 : block 534 = true := by decide +kernel
private theorem block_535 : block 535 = true := by decide +kernel

theorem checked_S066 (b : ℕ) (hl : 528 ≤ b) (hh : b < 536) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 528 ∨ b = 529 ∨ b = 530 ∨ b = 531 ∨ b = 532 ∨ b = 533 ∨ b = 534 ∨ b = 535 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_528
  · exact block_529
  · exact block_530
  · exact block_531
  · exact block_532
  · exact block_533
  · exact block_534
  · exact block_535

end BFAsymptotic.ExactNode.CachedNode10
