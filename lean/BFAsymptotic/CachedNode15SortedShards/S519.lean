import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3633 : block 3633 = true := by decide +kernel
private theorem block_3634 : block 3634 = true := by decide +kernel
private theorem block_3635 : block 3635 = true := by decide +kernel
private theorem block_3636 : block 3636 = true := by decide +kernel
private theorem block_3637 : block 3637 = true := by decide +kernel
private theorem block_3638 : block 3638 = true := by decide +kernel
private theorem block_3639 : block 3639 = true := by decide +kernel

theorem checked_S519 (b : ℕ) (hl : 3633 ≤ b) (hh : b < 3640) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3633 ∨ b = 3634 ∨ b = 3635 ∨ b = 3636 ∨ b = 3637 ∨ b = 3638 ∨ b = 3639 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3633
  · exact block_3634
  · exact block_3635
  · exact block_3636
  · exact block_3637
  · exact block_3638
  · exact block_3639

end BFAsymptotic.ExactNode.CachedNode15Sorted
