import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_594 : block 594 = true := by decide +kernel
private theorem block_595 : block 595 = true := by decide +kernel
private theorem block_596 : block 596 = true := by decide +kernel
private theorem block_597 : block 597 = true := by decide +kernel
private theorem block_598 : block 598 = true := by decide +kernel
private theorem block_599 : block 599 = true := by decide +kernel
private theorem block_600 : block 600 = true := by decide +kernel
private theorem block_601 : block 601 = true := by decide +kernel
private theorem block_602 : block 602 = true := by decide +kernel

theorem checked_S066 (b : ℕ) (hl : 594 ≤ b) (hh : b < 603) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 594 ∨ b = 595 ∨ b = 596 ∨ b = 597 ∨ b = 598 ∨ b = 599 ∨ b = 600 ∨ b = 601 ∨ b = 602 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_594
  · exact block_595
  · exact block_596
  · exact block_597
  · exact block_598
  · exact block_599
  · exact block_600
  · exact block_601
  · exact block_602

end BFAsymptotic.ExactNode.CachedNode16
