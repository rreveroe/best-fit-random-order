import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_588 : block 588 = true := by decide +kernel
private theorem block_589 : block 589 = true := by decide +kernel
private theorem block_590 : block 590 = true := by decide +kernel
private theorem block_591 : block 591 = true := by decide +kernel
private theorem block_592 : block 592 = true := by decide +kernel
private theorem block_593 : block 593 = true := by decide +kernel
private theorem block_594 : block 594 = true := by decide +kernel
private theorem block_595 : block 595 = true := by decide +kernel
private theorem block_596 : block 596 = true := by decide +kernel
private theorem block_597 : block 597 = true := by decide +kernel
private theorem block_598 : block 598 = true := by decide +kernel
private theorem block_599 : block 599 = true := by decide +kernel
private theorem block_600 : block 600 = true := by decide +kernel
private theorem block_601 : block 601 = true := by decide +kernel

theorem checked_S042 (b : ℕ) (hl : 588 ≤ b) (hh : b < 602) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 588 ∨ b = 589 ∨ b = 590 ∨ b = 591 ∨ b = 592 ∨ b = 593 ∨ b = 594 ∨ b = 595 ∨ b = 596 ∨ b = 597 ∨ b = 598 ∨ b = 599 ∨ b = 600 ∨ b = 601 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_588
  · exact block_589
  · exact block_590
  · exact block_591
  · exact block_592
  · exact block_593
  · exact block_594
  · exact block_595
  · exact block_596
  · exact block_597
  · exact block_598
  · exact block_599
  · exact block_600
  · exact block_601

end BFAsymptotic.ExactNode.CachedNode22
