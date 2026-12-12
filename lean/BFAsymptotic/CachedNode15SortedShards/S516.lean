import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3612 : block 3612 = true := by decide +kernel
private theorem block_3613 : block 3613 = true := by decide +kernel
private theorem block_3614 : block 3614 = true := by decide +kernel
private theorem block_3615 : block 3615 = true := by decide +kernel
private theorem block_3616 : block 3616 = true := by decide +kernel
private theorem block_3617 : block 3617 = true := by decide +kernel
private theorem block_3618 : block 3618 = true := by decide +kernel

theorem checked_S516 (b : ℕ) (hl : 3612 ≤ b) (hh : b < 3619) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3612 ∨ b = 3613 ∨ b = 3614 ∨ b = 3615 ∨ b = 3616 ∨ b = 3617 ∨ b = 3618 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3612
  · exact block_3613
  · exact block_3614
  · exact block_3615
  · exact block_3616
  · exact block_3617
  · exact block_3618

end BFAsymptotic.ExactNode.CachedNode15Sorted
