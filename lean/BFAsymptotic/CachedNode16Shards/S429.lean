import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3861 : block 3861 = true := by decide +kernel
private theorem block_3862 : block 3862 = true := by decide +kernel
private theorem block_3863 : block 3863 = true := by decide +kernel
private theorem block_3864 : block 3864 = true := by decide +kernel
private theorem block_3865 : block 3865 = true := by decide +kernel
private theorem block_3866 : block 3866 = true := by decide +kernel
private theorem block_3867 : block 3867 = true := by decide +kernel
private theorem block_3868 : block 3868 = true := by decide +kernel
private theorem block_3869 : block 3869 = true := by decide +kernel

theorem checked_S429 (b : ℕ) (hl : 3861 ≤ b) (hh : b < 3870) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3861 ∨ b = 3862 ∨ b = 3863 ∨ b = 3864 ∨ b = 3865 ∨ b = 3866 ∨ b = 3867 ∨ b = 3868 ∨ b = 3869 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3861
  · exact block_3862
  · exact block_3863
  · exact block_3864
  · exact block_3865
  · exact block_3866
  · exact block_3867
  · exact block_3868
  · exact block_3869

end BFAsymptotic.ExactNode.CachedNode16
