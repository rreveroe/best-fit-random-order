import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8848 : block 8848 = true := by decide +kernel
private theorem block_8849 : block 8849 = true := by decide +kernel
private theorem block_8850 : block 8850 = true := by decide +kernel
private theorem block_8851 : block 8851 = true := by decide +kernel
private theorem block_8852 : block 8852 = true := by decide +kernel
private theorem block_8853 : block 8853 = true := by decide +kernel
private theorem block_8854 : block 8854 = true := by decide +kernel
private theorem block_8855 : block 8855 = true := by decide +kernel
private theorem block_8856 : block 8856 = true := by decide +kernel
private theorem block_8857 : block 8857 = true := by decide +kernel
private theorem block_8858 : block 8858 = true := by decide +kernel
private theorem block_8859 : block 8859 = true := by decide +kernel
private theorem block_8860 : block 8860 = true := by decide +kernel
private theorem block_8861 : block 8861 = true := by decide +kernel

theorem checked_S632 (b : ℕ) (hl : 8848 ≤ b) (hh : b < 8862) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8848 ∨ b = 8849 ∨ b = 8850 ∨ b = 8851 ∨ b = 8852 ∨ b = 8853 ∨ b = 8854 ∨ b = 8855 ∨ b = 8856 ∨ b = 8857 ∨ b = 8858 ∨ b = 8859 ∨ b = 8860 ∨ b = 8861 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8848
  · exact block_8849
  · exact block_8850
  · exact block_8851
  · exact block_8852
  · exact block_8853
  · exact block_8854
  · exact block_8855
  · exact block_8856
  · exact block_8857
  · exact block_8858
  · exact block_8859
  · exact block_8860
  · exact block_8861

end BFAsymptotic.ExactNode.CachedNode22
