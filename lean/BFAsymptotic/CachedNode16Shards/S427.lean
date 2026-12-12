import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3843 : block 3843 = true := by decide +kernel
private theorem block_3844 : block 3844 = true := by decide +kernel
private theorem block_3845 : block 3845 = true := by decide +kernel
private theorem block_3846 : block 3846 = true := by decide +kernel
private theorem block_3847 : block 3847 = true := by decide +kernel
private theorem block_3848 : block 3848 = true := by decide +kernel
private theorem block_3849 : block 3849 = true := by decide +kernel
private theorem block_3850 : block 3850 = true := by decide +kernel
private theorem block_3851 : block 3851 = true := by decide +kernel

theorem checked_S427 (b : ℕ) (hl : 3843 ≤ b) (hh : b < 3852) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3843 ∨ b = 3844 ∨ b = 3845 ∨ b = 3846 ∨ b = 3847 ∨ b = 3848 ∨ b = 3849 ∨ b = 3850 ∨ b = 3851 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3843
  · exact block_3844
  · exact block_3845
  · exact block_3846
  · exact block_3847
  · exact block_3848
  · exact block_3849
  · exact block_3850
  · exact block_3851

end BFAsymptotic.ExactNode.CachedNode16
