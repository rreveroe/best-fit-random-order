import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_846 : block 846 = true := by decide +kernel
private theorem block_847 : block 847 = true := by decide +kernel
private theorem block_848 : block 848 = true := by decide +kernel
private theorem block_849 : block 849 = true := by decide +kernel
private theorem block_850 : block 850 = true := by decide +kernel
private theorem block_851 : block 851 = true := by decide +kernel
private theorem block_852 : block 852 = true := by decide +kernel
private theorem block_853 : block 853 = true := by decide +kernel
private theorem block_854 : block 854 = true := by decide +kernel

theorem checked_S094 (b : ℕ) (hl : 846 ≤ b) (hh : b < 855) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 846 ∨ b = 847 ∨ b = 848 ∨ b = 849 ∨ b = 850 ∨ b = 851 ∨ b = 852 ∨ b = 853 ∨ b = 854 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_846
  · exact block_847
  · exact block_848
  · exact block_849
  · exact block_850
  · exact block_851
  · exact block_852
  · exact block_853
  · exact block_854

end BFAsymptotic.ExactNode.CachedNode16
