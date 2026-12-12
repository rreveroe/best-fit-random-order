import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_850 : block 850 = true := by decide +kernel
private theorem block_851 : block 851 = true := by decide +kernel
private theorem block_852 : block 852 = true := by decide +kernel
private theorem block_853 : block 853 = true := by decide +kernel
private theorem block_854 : block 854 = true := by decide +kernel
private theorem block_855 : block 855 = true := by decide +kernel
private theorem block_856 : block 856 = true := by decide +kernel
private theorem block_857 : block 857 = true := by decide +kernel
private theorem block_858 : block 858 = true := by decide +kernel
private theorem block_859 : block 859 = true := by decide +kernel

theorem checked_S085 (b : ℕ) (hl : 850 ≤ b) (hh : b < 860) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 850 ∨ b = 851 ∨ b = 852 ∨ b = 853 ∨ b = 854 ∨ b = 855 ∨ b = 856 ∨ b = 857 ∨ b = 858 ∨ b = 859 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_850
  · exact block_851
  · exact block_852
  · exact block_853
  · exact block_854
  · exact block_855
  · exact block_856
  · exact block_857
  · exact block_858
  · exact block_859

end BFAsymptotic.ExactNode.CachedNode12
