import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3584 : block 3584 = true := by decide +kernel
private theorem block_3585 : block 3585 = true := by decide +kernel
private theorem block_3586 : block 3586 = true := by decide +kernel
private theorem block_3587 : block 3587 = true := by decide +kernel
private theorem block_3588 : block 3588 = true := by decide +kernel
private theorem block_3589 : block 3589 = true := by decide +kernel
private theorem block_3590 : block 3590 = true := by decide +kernel

theorem checked_S512 (b : ℕ) (hl : 3584 ≤ b) (hh : b < 3591) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3584 ∨ b = 3585 ∨ b = 3586 ∨ b = 3587 ∨ b = 3588 ∨ b = 3589 ∨ b = 3590 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3584
  · exact block_3585
  · exact block_3586
  · exact block_3587
  · exact block_3588
  · exact block_3589
  · exact block_3590

end BFAsymptotic.ExactNode.CachedNode15Sorted
