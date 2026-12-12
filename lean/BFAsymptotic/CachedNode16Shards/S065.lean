import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_585 : block 585 = true := by decide +kernel
private theorem block_586 : block 586 = true := by decide +kernel
private theorem block_587 : block 587 = true := by decide +kernel
private theorem block_588 : block 588 = true := by decide +kernel
private theorem block_589 : block 589 = true := by decide +kernel
private theorem block_590 : block 590 = true := by decide +kernel
private theorem block_591 : block 591 = true := by decide +kernel
private theorem block_592 : block 592 = true := by decide +kernel
private theorem block_593 : block 593 = true := by decide +kernel

theorem checked_S065 (b : ℕ) (hl : 585 ≤ b) (hh : b < 594) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 585 ∨ b = 586 ∨ b = 587 ∨ b = 588 ∨ b = 589 ∨ b = 590 ∨ b = 591 ∨ b = 592 ∨ b = 593 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_585
  · exact block_586
  · exact block_587
  · exact block_588
  · exact block_589
  · exact block_590
  · exact block_591
  · exact block_592
  · exact block_593

end BFAsymptotic.ExactNode.CachedNode16
