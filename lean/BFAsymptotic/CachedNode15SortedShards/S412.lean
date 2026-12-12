import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2884 : block 2884 = true := by decide +kernel
private theorem block_2885 : block 2885 = true := by decide +kernel
private theorem block_2886 : block 2886 = true := by decide +kernel
private theorem block_2887 : block 2887 = true := by decide +kernel
private theorem block_2888 : block 2888 = true := by decide +kernel
private theorem block_2889 : block 2889 = true := by decide +kernel
private theorem block_2890 : block 2890 = true := by decide +kernel

theorem checked_S412 (b : ℕ) (hl : 2884 ≤ b) (hh : b < 2891) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2884 ∨ b = 2885 ∨ b = 2886 ∨ b = 2887 ∨ b = 2888 ∨ b = 2889 ∨ b = 2890 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2884
  · exact block_2885
  · exact block_2886
  · exact block_2887
  · exact block_2888
  · exact block_2889
  · exact block_2890

end BFAsymptotic.ExactNode.CachedNode15Sorted
