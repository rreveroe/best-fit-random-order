import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2758 : block 2758 = true := by decide +kernel
private theorem block_2759 : block 2759 = true := by decide +kernel
private theorem block_2760 : block 2760 = true := by decide +kernel
private theorem block_2761 : block 2761 = true := by decide +kernel
private theorem block_2762 : block 2762 = true := by decide +kernel
private theorem block_2763 : block 2763 = true := by decide +kernel
private theorem block_2764 : block 2764 = true := by decide +kernel

theorem checked_S394 (b : ℕ) (hl : 2758 ≤ b) (hh : b < 2765) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2758 ∨ b = 2759 ∨ b = 2760 ∨ b = 2761 ∨ b = 2762 ∨ b = 2763 ∨ b = 2764 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2758
  · exact block_2759
  · exact block_2760
  · exact block_2761
  · exact block_2762
  · exact block_2763
  · exact block_2764

end BFAsymptotic.ExactNode.CachedNode15Sorted
