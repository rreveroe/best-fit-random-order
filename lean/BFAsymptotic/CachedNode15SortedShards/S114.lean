import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_798 : block 798 = true := by decide +kernel
private theorem block_799 : block 799 = true := by decide +kernel
private theorem block_800 : block 800 = true := by decide +kernel
private theorem block_801 : block 801 = true := by decide +kernel
private theorem block_802 : block 802 = true := by decide +kernel
private theorem block_803 : block 803 = true := by decide +kernel
private theorem block_804 : block 804 = true := by decide +kernel

theorem checked_S114 (b : ℕ) (hl : 798 ≤ b) (hh : b < 805) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 798 ∨ b = 799 ∨ b = 800 ∨ b = 801 ∨ b = 802 ∨ b = 803 ∨ b = 804 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_798
  · exact block_799
  · exact block_800
  · exact block_801
  · exact block_802
  · exact block_803
  · exact block_804

end BFAsymptotic.ExactNode.CachedNode15Sorted
