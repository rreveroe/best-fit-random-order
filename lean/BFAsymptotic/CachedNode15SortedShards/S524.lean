import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3668 : block 3668 = true := by decide +kernel
private theorem block_3669 : block 3669 = true := by decide +kernel

theorem checked_S524 (b : ℕ) (hl : 3668 ≤ b) (hh : b < 3675) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3668 ∨ b = 3669 := by omega
  rcases h with rfl | rfl
  · exact block_3668
  · exact block_3669

end BFAsymptotic.ExactNode.CachedNode15Sorted
