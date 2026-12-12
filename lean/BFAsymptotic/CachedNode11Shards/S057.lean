import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_570 : block 570 = true := by decide +kernel
private theorem block_571 : block 571 = true := by decide +kernel
private theorem block_572 : block 572 = true := by decide +kernel
private theorem block_573 : block 573 = true := by decide +kernel
private theorem block_574 : block 574 = true := by decide +kernel
private theorem block_575 : block 575 = true := by decide +kernel
private theorem block_576 : block 576 = true := by decide +kernel
private theorem block_577 : block 577 = true := by decide +kernel
private theorem block_578 : block 578 = true := by decide +kernel
private theorem block_579 : block 579 = true := by decide +kernel

theorem checked_S057 (b : ℕ) (hl : 570 ≤ b) (hh : b < 580) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 570 ∨ b = 571 ∨ b = 572 ∨ b = 573 ∨ b = 574 ∨ b = 575 ∨ b = 576 ∨ b = 577 ∨ b = 578 ∨ b = 579 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_570
  · exact block_571
  · exact block_572
  · exact block_573
  · exact block_574
  · exact block_575
  · exact block_576
  · exact block_577
  · exact block_578
  · exact block_579

end BFAsymptotic.ExactNode.CachedNode11
