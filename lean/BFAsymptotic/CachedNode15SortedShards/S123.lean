import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_861 : block 861 = true := by decide +kernel
private theorem block_862 : block 862 = true := by decide +kernel
private theorem block_863 : block 863 = true := by decide +kernel
private theorem block_864 : block 864 = true := by decide +kernel
private theorem block_865 : block 865 = true := by decide +kernel
private theorem block_866 : block 866 = true := by decide +kernel
private theorem block_867 : block 867 = true := by decide +kernel

theorem checked_S123 (b : ℕ) (hl : 861 ≤ b) (hh : b < 868) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 861 ∨ b = 862 ∨ b = 863 ∨ b = 864 ∨ b = 865 ∨ b = 866 ∨ b = 867 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_861
  · exact block_862
  · exact block_863
  · exact block_864
  · exact block_865
  · exact block_866
  · exact block_867

end BFAsymptotic.ExactNode.CachedNode15Sorted
