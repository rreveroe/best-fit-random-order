import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_707 : block 707 = true := by decide +kernel
private theorem block_708 : block 708 = true := by decide +kernel
private theorem block_709 : block 709 = true := by decide +kernel
private theorem block_710 : block 710 = true := by decide +kernel
private theorem block_711 : block 711 = true := by decide +kernel
private theorem block_712 : block 712 = true := by decide +kernel
private theorem block_713 : block 713 = true := by decide +kernel

theorem checked_S101 (b : ℕ) (hl : 707 ≤ b) (hh : b < 714) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 707 ∨ b = 708 ∨ b = 709 ∨ b = 710 ∨ b = 711 ∨ b = 712 ∨ b = 713 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_707
  · exact block_708
  · exact block_709
  · exact block_710
  · exact block_711
  · exact block_712
  · exact block_713

end BFAsymptotic.ExactNode.CachedNode15Sorted
