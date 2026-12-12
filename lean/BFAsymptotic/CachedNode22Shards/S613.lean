import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8582 : block 8582 = true := by decide +kernel
private theorem block_8583 : block 8583 = true := by decide +kernel
private theorem block_8584 : block 8584 = true := by decide +kernel
private theorem block_8585 : block 8585 = true := by decide +kernel
private theorem block_8586 : block 8586 = true := by decide +kernel
private theorem block_8587 : block 8587 = true := by decide +kernel
private theorem block_8588 : block 8588 = true := by decide +kernel
private theorem block_8589 : block 8589 = true := by decide +kernel
private theorem block_8590 : block 8590 = true := by decide +kernel
private theorem block_8591 : block 8591 = true := by decide +kernel
private theorem block_8592 : block 8592 = true := by decide +kernel
private theorem block_8593 : block 8593 = true := by decide +kernel
private theorem block_8594 : block 8594 = true := by decide +kernel
private theorem block_8595 : block 8595 = true := by decide +kernel

theorem checked_S613 (b : ℕ) (hl : 8582 ≤ b) (hh : b < 8596) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8582 ∨ b = 8583 ∨ b = 8584 ∨ b = 8585 ∨ b = 8586 ∨ b = 8587 ∨ b = 8588 ∨ b = 8589 ∨ b = 8590 ∨ b = 8591 ∨ b = 8592 ∨ b = 8593 ∨ b = 8594 ∨ b = 8595 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8582
  · exact block_8583
  · exact block_8584
  · exact block_8585
  · exact block_8586
  · exact block_8587
  · exact block_8588
  · exact block_8589
  · exact block_8590
  · exact block_8591
  · exact block_8592
  · exact block_8593
  · exact block_8594
  · exact block_8595

end BFAsymptotic.ExactNode.CachedNode22
