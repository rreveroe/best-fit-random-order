import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3591 : block 3591 = true := by decide +kernel
private theorem block_3592 : block 3592 = true := by decide +kernel
private theorem block_3593 : block 3593 = true := by decide +kernel
private theorem block_3594 : block 3594 = true := by decide +kernel
private theorem block_3595 : block 3595 = true := by decide +kernel
private theorem block_3596 : block 3596 = true := by decide +kernel
private theorem block_3597 : block 3597 = true := by decide +kernel

theorem checked_S513 (b : ℕ) (hl : 3591 ≤ b) (hh : b < 3598) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3591 ∨ b = 3592 ∨ b = 3593 ∨ b = 3594 ∨ b = 3595 ∨ b = 3596 ∨ b = 3597 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3591
  · exact block_3592
  · exact block_3593
  · exact block_3594
  · exact block_3595
  · exact block_3596
  · exact block_3597

end BFAsymptotic.ExactNode.CachedNode15Sorted
