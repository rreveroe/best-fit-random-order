import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_868 : block 868 = true := by decide +kernel
private theorem block_869 : block 869 = true := by decide +kernel
private theorem block_870 : block 870 = true := by decide +kernel
private theorem block_871 : block 871 = true := by decide +kernel
private theorem block_872 : block 872 = true := by decide +kernel
private theorem block_873 : block 873 = true := by decide +kernel
private theorem block_874 : block 874 = true := by decide +kernel

theorem checked_S124 (b : ℕ) (hl : 868 ≤ b) (hh : b < 875) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 868 ∨ b = 869 ∨ b = 870 ∨ b = 871 ∨ b = 872 ∨ b = 873 ∨ b = 874 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_868
  · exact block_869
  · exact block_870
  · exact block_871
  · exact block_872
  · exact block_873
  · exact block_874

end BFAsymptotic.ExactNode.CachedNode15Sorted
