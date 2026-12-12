import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_882 : block 882 = true := by decide +kernel
private theorem block_883 : block 883 = true := by decide +kernel
private theorem block_884 : block 884 = true := by decide +kernel
private theorem block_885 : block 885 = true := by decide +kernel
private theorem block_886 : block 886 = true := by decide +kernel
private theorem block_887 : block 887 = true := by decide +kernel
private theorem block_888 : block 888 = true := by decide +kernel

theorem checked_S126 (b : ℕ) (hl : 882 ≤ b) (hh : b < 889) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 882 ∨ b = 883 ∨ b = 884 ∨ b = 885 ∨ b = 886 ∨ b = 887 ∨ b = 888 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_882
  · exact block_883
  · exact block_884
  · exact block_885
  · exact block_886
  · exact block_887
  · exact block_888

end BFAsymptotic.ExactNode.CachedNode15Sorted
