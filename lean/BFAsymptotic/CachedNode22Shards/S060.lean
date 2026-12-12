import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_840 : block 840 = true := by decide +kernel
private theorem block_841 : block 841 = true := by decide +kernel
private theorem block_842 : block 842 = true := by decide +kernel
private theorem block_843 : block 843 = true := by decide +kernel
private theorem block_844 : block 844 = true := by decide +kernel
private theorem block_845 : block 845 = true := by decide +kernel
private theorem block_846 : block 846 = true := by decide +kernel
private theorem block_847 : block 847 = true := by decide +kernel
private theorem block_848 : block 848 = true := by decide +kernel
private theorem block_849 : block 849 = true := by decide +kernel
private theorem block_850 : block 850 = true := by decide +kernel
private theorem block_851 : block 851 = true := by decide +kernel
private theorem block_852 : block 852 = true := by decide +kernel
private theorem block_853 : block 853 = true := by decide +kernel

theorem checked_S060 (b : ℕ) (hl : 840 ≤ b) (hh : b < 854) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 840 ∨ b = 841 ∨ b = 842 ∨ b = 843 ∨ b = 844 ∨ b = 845 ∨ b = 846 ∨ b = 847 ∨ b = 848 ∨ b = 849 ∨ b = 850 ∨ b = 851 ∨ b = 852 ∨ b = 853 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_840
  · exact block_841
  · exact block_842
  · exact block_843
  · exact block_844
  · exact block_845
  · exact block_846
  · exact block_847
  · exact block_848
  · exact block_849
  · exact block_850
  · exact block_851
  · exact block_852
  · exact block_853

end BFAsymptotic.ExactNode.CachedNode22
