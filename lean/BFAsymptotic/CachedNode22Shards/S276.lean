import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3864 : block 3864 = true := by decide +kernel
private theorem block_3865 : block 3865 = true := by decide +kernel
private theorem block_3866 : block 3866 = true := by decide +kernel
private theorem block_3867 : block 3867 = true := by decide +kernel
private theorem block_3868 : block 3868 = true := by decide +kernel
private theorem block_3869 : block 3869 = true := by decide +kernel
private theorem block_3870 : block 3870 = true := by decide +kernel
private theorem block_3871 : block 3871 = true := by decide +kernel
private theorem block_3872 : block 3872 = true := by decide +kernel
private theorem block_3873 : block 3873 = true := by decide +kernel
private theorem block_3874 : block 3874 = true := by decide +kernel
private theorem block_3875 : block 3875 = true := by decide +kernel
private theorem block_3876 : block 3876 = true := by decide +kernel
private theorem block_3877 : block 3877 = true := by decide +kernel

theorem checked_S276 (b : ℕ) (hl : 3864 ≤ b) (hh : b < 3878) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3864 ∨ b = 3865 ∨ b = 3866 ∨ b = 3867 ∨ b = 3868 ∨ b = 3869 ∨ b = 3870 ∨ b = 3871 ∨ b = 3872 ∨ b = 3873 ∨ b = 3874 ∨ b = 3875 ∨ b = 3876 ∨ b = 3877 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3864
  · exact block_3865
  · exact block_3866
  · exact block_3867
  · exact block_3868
  · exact block_3869
  · exact block_3870
  · exact block_3871
  · exact block_3872
  · exact block_3873
  · exact block_3874
  · exact block_3875
  · exact block_3876
  · exact block_3877

end BFAsymptotic.ExactNode.CachedNode22
