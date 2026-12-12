import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7588 : block 7588 = true := by decide +kernel
private theorem block_7589 : block 7589 = true := by decide +kernel
private theorem block_7590 : block 7590 = true := by decide +kernel
private theorem block_7591 : block 7591 = true := by decide +kernel
private theorem block_7592 : block 7592 = true := by decide +kernel
private theorem block_7593 : block 7593 = true := by decide +kernel
private theorem block_7594 : block 7594 = true := by decide +kernel
private theorem block_7595 : block 7595 = true := by decide +kernel
private theorem block_7596 : block 7596 = true := by decide +kernel
private theorem block_7597 : block 7597 = true := by decide +kernel
private theorem block_7598 : block 7598 = true := by decide +kernel
private theorem block_7599 : block 7599 = true := by decide +kernel
private theorem block_7600 : block 7600 = true := by decide +kernel
private theorem block_7601 : block 7601 = true := by decide +kernel

theorem checked_S542 (b : ℕ) (hl : 7588 ≤ b) (hh : b < 7602) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7588 ∨ b = 7589 ∨ b = 7590 ∨ b = 7591 ∨ b = 7592 ∨ b = 7593 ∨ b = 7594 ∨ b = 7595 ∨ b = 7596 ∨ b = 7597 ∨ b = 7598 ∨ b = 7599 ∨ b = 7600 ∨ b = 7601 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7588
  · exact block_7589
  · exact block_7590
  · exact block_7591
  · exact block_7592
  · exact block_7593
  · exact block_7594
  · exact block_7595
  · exact block_7596
  · exact block_7597
  · exact block_7598
  · exact block_7599
  · exact block_7600
  · exact block_7601

end BFAsymptotic.ExactNode.CachedNode22
