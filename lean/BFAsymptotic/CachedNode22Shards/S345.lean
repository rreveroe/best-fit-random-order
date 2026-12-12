import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4830 : block 4830 = true := by decide +kernel
private theorem block_4831 : block 4831 = true := by decide +kernel
private theorem block_4832 : block 4832 = true := by decide +kernel
private theorem block_4833 : block 4833 = true := by decide +kernel
private theorem block_4834 : block 4834 = true := by decide +kernel
private theorem block_4835 : block 4835 = true := by decide +kernel
private theorem block_4836 : block 4836 = true := by decide +kernel
private theorem block_4837 : block 4837 = true := by decide +kernel
private theorem block_4838 : block 4838 = true := by decide +kernel
private theorem block_4839 : block 4839 = true := by decide +kernel
private theorem block_4840 : block 4840 = true := by decide +kernel
private theorem block_4841 : block 4841 = true := by decide +kernel
private theorem block_4842 : block 4842 = true := by decide +kernel
private theorem block_4843 : block 4843 = true := by decide +kernel

theorem checked_S345 (b : ℕ) (hl : 4830 ≤ b) (hh : b < 4844) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4830 ∨ b = 4831 ∨ b = 4832 ∨ b = 4833 ∨ b = 4834 ∨ b = 4835 ∨ b = 4836 ∨ b = 4837 ∨ b = 4838 ∨ b = 4839 ∨ b = 4840 ∨ b = 4841 ∨ b = 4842 ∨ b = 4843 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4830
  · exact block_4831
  · exact block_4832
  · exact block_4833
  · exact block_4834
  · exact block_4835
  · exact block_4836
  · exact block_4837
  · exact block_4838
  · exact block_4839
  · exact block_4840
  · exact block_4841
  · exact block_4842
  · exact block_4843

end BFAsymptotic.ExactNode.CachedNode22
