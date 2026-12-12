import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4900 : block 4900 = true := by decide +kernel
private theorem block_4901 : block 4901 = true := by decide +kernel
private theorem block_4902 : block 4902 = true := by decide +kernel
private theorem block_4903 : block 4903 = true := by decide +kernel
private theorem block_4904 : block 4904 = true := by decide +kernel
private theorem block_4905 : block 4905 = true := by decide +kernel
private theorem block_4906 : block 4906 = true := by decide +kernel
private theorem block_4907 : block 4907 = true := by decide +kernel
private theorem block_4908 : block 4908 = true := by decide +kernel
private theorem block_4909 : block 4909 = true := by decide +kernel
private theorem block_4910 : block 4910 = true := by decide +kernel
private theorem block_4911 : block 4911 = true := by decide +kernel
private theorem block_4912 : block 4912 = true := by decide +kernel
private theorem block_4913 : block 4913 = true := by decide +kernel

theorem checked_S350 (b : ℕ) (hl : 4900 ≤ b) (hh : b < 4914) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4900 ∨ b = 4901 ∨ b = 4902 ∨ b = 4903 ∨ b = 4904 ∨ b = 4905 ∨ b = 4906 ∨ b = 4907 ∨ b = 4908 ∨ b = 4909 ∨ b = 4910 ∨ b = 4911 ∨ b = 4912 ∨ b = 4913 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4900
  · exact block_4901
  · exact block_4902
  · exact block_4903
  · exact block_4904
  · exact block_4905
  · exact block_4906
  · exact block_4907
  · exact block_4908
  · exact block_4909
  · exact block_4910
  · exact block_4911
  · exact block_4912
  · exact block_4913

end BFAsymptotic.ExactNode.CachedNode22
