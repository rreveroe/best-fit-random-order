import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3870 : block 3870 = true := by decide +kernel
private theorem block_3871 : block 3871 = true := by decide +kernel
private theorem block_3872 : block 3872 = true := by decide +kernel
private theorem block_3873 : block 3873 = true := by decide +kernel
private theorem block_3874 : block 3874 = true := by decide +kernel
private theorem block_3875 : block 3875 = true := by decide +kernel
private theorem block_3876 : block 3876 = true := by decide +kernel
private theorem block_3877 : block 3877 = true := by decide +kernel
private theorem block_3878 : block 3878 = true := by decide +kernel

theorem checked_S430 (b : ℕ) (hl : 3870 ≤ b) (hh : b < 3879) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3870 ∨ b = 3871 ∨ b = 3872 ∨ b = 3873 ∨ b = 3874 ∨ b = 3875 ∨ b = 3876 ∨ b = 3877 ∨ b = 3878 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3870
  · exact block_3871
  · exact block_3872
  · exact block_3873
  · exact block_3874
  · exact block_3875
  · exact block_3876
  · exact block_3877
  · exact block_3878

end BFAsymptotic.ExactNode.CachedNode16
