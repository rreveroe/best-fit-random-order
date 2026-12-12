import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_860 : block 860 = true := by decide +kernel
private theorem block_861 : block 861 = true := by decide +kernel
private theorem block_862 : block 862 = true := by decide +kernel
private theorem block_863 : block 863 = true := by decide +kernel
private theorem block_864 : block 864 = true := by decide +kernel
private theorem block_865 : block 865 = true := by decide +kernel
private theorem block_866 : block 866 = true := by decide +kernel
private theorem block_867 : block 867 = true := by decide +kernel
private theorem block_868 : block 868 = true := by decide +kernel
private theorem block_869 : block 869 = true := by decide +kernel

theorem checked_S086 (b : ℕ) (hl : 860 ≤ b) (hh : b < 870) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 860 ∨ b = 861 ∨ b = 862 ∨ b = 863 ∨ b = 864 ∨ b = 865 ∨ b = 866 ∨ b = 867 ∨ b = 868 ∨ b = 869 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_860
  · exact block_861
  · exact block_862
  · exact block_863
  · exact block_864
  · exact block_865
  · exact block_866
  · exact block_867
  · exact block_868
  · exact block_869

end BFAsymptotic.ExactNode.CachedNode11
