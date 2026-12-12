import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_549 : block 549 = true := by decide +kernel
private theorem block_550 : block 550 = true := by decide +kernel
private theorem block_551 : block 551 = true := by decide +kernel
private theorem block_552 : block 552 = true := by decide +kernel
private theorem block_553 : block 553 = true := by decide +kernel
private theorem block_554 : block 554 = true := by decide +kernel
private theorem block_555 : block 555 = true := by decide +kernel
private theorem block_556 : block 556 = true := by decide +kernel
private theorem block_557 : block 557 = true := by decide +kernel

theorem checked_S061 (b : ℕ) (hl : 549 ≤ b) (hh : b < 558) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 549 ∨ b = 550 ∨ b = 551 ∨ b = 552 ∨ b = 553 ∨ b = 554 ∨ b = 555 ∨ b = 556 ∨ b = 557 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_549
  · exact block_550
  · exact block_551
  · exact block_552
  · exact block_553
  · exact block_554
  · exact block_555
  · exact block_556
  · exact block_557

end BFAsymptotic.ExactNode.CachedNode16
