import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4858 : block 4858 = true := by decide +kernel
private theorem block_4859 : block 4859 = true := by decide +kernel
private theorem block_4860 : block 4860 = true := by decide +kernel
private theorem block_4861 : block 4861 = true := by decide +kernel
private theorem block_4862 : block 4862 = true := by decide +kernel
private theorem block_4863 : block 4863 = true := by decide +kernel
private theorem block_4864 : block 4864 = true := by decide +kernel
private theorem block_4865 : block 4865 = true := by decide +kernel
private theorem block_4866 : block 4866 = true := by decide +kernel
private theorem block_4867 : block 4867 = true := by decide +kernel
private theorem block_4868 : block 4868 = true := by decide +kernel
private theorem block_4869 : block 4869 = true := by decide +kernel
private theorem block_4870 : block 4870 = true := by decide +kernel
private theorem block_4871 : block 4871 = true := by decide +kernel

theorem checked_S347 (b : ℕ) (hl : 4858 ≤ b) (hh : b < 4872) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4858 ∨ b = 4859 ∨ b = 4860 ∨ b = 4861 ∨ b = 4862 ∨ b = 4863 ∨ b = 4864 ∨ b = 4865 ∨ b = 4866 ∨ b = 4867 ∨ b = 4868 ∨ b = 4869 ∨ b = 4870 ∨ b = 4871 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4858
  · exact block_4859
  · exact block_4860
  · exact block_4861
  · exact block_4862
  · exact block_4863
  · exact block_4864
  · exact block_4865
  · exact block_4866
  · exact block_4867
  · exact block_4868
  · exact block_4869
  · exact block_4870
  · exact block_4871

end BFAsymptotic.ExactNode.CachedNode22
