import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_854 : block 854 = true := by decide +kernel
private theorem block_855 : block 855 = true := by decide +kernel
private theorem block_856 : block 856 = true := by decide +kernel
private theorem block_857 : block 857 = true := by decide +kernel
private theorem block_858 : block 858 = true := by decide +kernel
private theorem block_859 : block 859 = true := by decide +kernel
private theorem block_860 : block 860 = true := by decide +kernel
private theorem block_861 : block 861 = true := by decide +kernel
private theorem block_862 : block 862 = true := by decide +kernel
private theorem block_863 : block 863 = true := by decide +kernel
private theorem block_864 : block 864 = true := by decide +kernel
private theorem block_865 : block 865 = true := by decide +kernel
private theorem block_866 : block 866 = true := by decide +kernel
private theorem block_867 : block 867 = true := by decide +kernel

theorem checked_S061 (b : ℕ) (hl : 854 ≤ b) (hh : b < 868) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 854 ∨ b = 855 ∨ b = 856 ∨ b = 857 ∨ b = 858 ∨ b = 859 ∨ b = 860 ∨ b = 861 ∨ b = 862 ∨ b = 863 ∨ b = 864 ∨ b = 865 ∨ b = 866 ∨ b = 867 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_854
  · exact block_855
  · exact block_856
  · exact block_857
  · exact block_858
  · exact block_859
  · exact block_860
  · exact block_861
  · exact block_862
  · exact block_863
  · exact block_864
  · exact block_865
  · exact block_866
  · exact block_867

end BFAsymptotic.ExactNode.CachedNode22
