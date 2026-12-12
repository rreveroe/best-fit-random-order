import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_875 : block 875 = true := by decide +kernel
private theorem block_876 : block 876 = true := by decide +kernel
private theorem block_877 : block 877 = true := by decide +kernel
private theorem block_878 : block 878 = true := by decide +kernel
private theorem block_879 : block 879 = true := by decide +kernel
private theorem block_880 : block 880 = true := by decide +kernel
private theorem block_881 : block 881 = true := by decide +kernel

theorem checked_S125 (b : ℕ) (hl : 875 ≤ b) (hh : b < 882) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 875 ∨ b = 876 ∨ b = 877 ∨ b = 878 ∨ b = 879 ∨ b = 880 ∨ b = 881 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_875
  · exact block_876
  · exact block_877
  · exact block_878
  · exact block_879
  · exact block_880
  · exact block_881

end BFAsymptotic.ExactNode.CachedNode15Sorted
