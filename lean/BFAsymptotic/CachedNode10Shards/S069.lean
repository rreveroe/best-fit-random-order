import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_552 : block 552 = true := by decide +kernel
private theorem block_553 : block 553 = true := by decide +kernel
private theorem block_554 : block 554 = true := by decide +kernel
private theorem block_555 : block 555 = true := by decide +kernel
private theorem block_556 : block 556 = true := by decide +kernel
private theorem block_557 : block 557 = true := by decide +kernel
private theorem block_558 : block 558 = true := by decide +kernel
private theorem block_559 : block 559 = true := by decide +kernel

theorem checked_S069 (b : ℕ) (hl : 552 ≤ b) (hh : b < 560) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 552 ∨ b = 553 ∨ b = 554 ∨ b = 555 ∨ b = 556 ∨ b = 557 ∨ b = 558 ∨ b = 559 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_552
  · exact block_553
  · exact block_554
  · exact block_555
  · exact block_556
  · exact block_557
  · exact block_558
  · exact block_559

end BFAsymptotic.ExactNode.CachedNode10
