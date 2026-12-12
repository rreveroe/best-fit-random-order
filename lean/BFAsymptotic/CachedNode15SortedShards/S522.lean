import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3654 : block 3654 = true := by decide +kernel
private theorem block_3655 : block 3655 = true := by decide +kernel
private theorem block_3656 : block 3656 = true := by decide +kernel
private theorem block_3657 : block 3657 = true := by decide +kernel
private theorem block_3658 : block 3658 = true := by decide +kernel
private theorem block_3659 : block 3659 = true := by decide +kernel
private theorem block_3660 : block 3660 = true := by decide +kernel

theorem checked_S522 (b : ℕ) (hl : 3654 ≤ b) (hh : b < 3661) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3654 ∨ b = 3655 ∨ b = 3656 ∨ b = 3657 ∨ b = 3658 ∨ b = 3659 ∨ b = 3660 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3654
  · exact block_3655
  · exact block_3656
  · exact block_3657
  · exact block_3658
  · exact block_3659
  · exact block_3660

end BFAsymptotic.ExactNode.CachedNode15Sorted
