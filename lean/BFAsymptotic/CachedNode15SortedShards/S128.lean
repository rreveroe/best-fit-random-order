import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_896 : block 896 = true := by decide +kernel
private theorem block_897 : block 897 = true := by decide +kernel
private theorem block_898 : block 898 = true := by decide +kernel
private theorem block_899 : block 899 = true := by decide +kernel
private theorem block_900 : block 900 = true := by decide +kernel
private theorem block_901 : block 901 = true := by decide +kernel
private theorem block_902 : block 902 = true := by decide +kernel

theorem checked_S128 (b : ℕ) (hl : 896 ≤ b) (hh : b < 903) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 896 ∨ b = 897 ∨ b = 898 ∨ b = 899 ∨ b = 900 ∨ b = 901 ∨ b = 902 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_896
  · exact block_897
  · exact block_898
  · exact block_899
  · exact block_900
  · exact block_901
  · exact block_902

end BFAsymptotic.ExactNode.CachedNode15Sorted
