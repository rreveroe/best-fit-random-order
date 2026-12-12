import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_848 : block 848 = true := by decide +kernel
private theorem block_849 : block 849 = true := by decide +kernel
private theorem block_850 : block 850 = true := by decide +kernel
private theorem block_851 : block 851 = true := by decide +kernel
private theorem block_852 : block 852 = true := by decide +kernel
private theorem block_853 : block 853 = true := by decide +kernel
private theorem block_854 : block 854 = true := by decide +kernel
private theorem block_855 : block 855 = true := by decide +kernel

theorem checked_S106 (b : ℕ) (hl : 848 ≤ b) (hh : b < 856) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 848 ∨ b = 849 ∨ b = 850 ∨ b = 851 ∨ b = 852 ∨ b = 853 ∨ b = 854 ∨ b = 855 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_848
  · exact block_849
  · exact block_850
  · exact block_851
  · exact block_852
  · exact block_853
  · exact block_854
  · exact block_855

end BFAsymptotic.ExactNode.CachedNode10
