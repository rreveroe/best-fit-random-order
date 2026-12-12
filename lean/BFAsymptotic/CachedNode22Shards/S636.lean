import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8904 : block 8904 = true := by decide +kernel
private theorem block_8905 : block 8905 = true := by decide +kernel
private theorem block_8906 : block 8906 = true := by decide +kernel
private theorem block_8907 : block 8907 = true := by decide +kernel
private theorem block_8908 : block 8908 = true := by decide +kernel
private theorem block_8909 : block 8909 = true := by decide +kernel
private theorem block_8910 : block 8910 = true := by decide +kernel
private theorem block_8911 : block 8911 = true := by decide +kernel
private theorem block_8912 : block 8912 = true := by decide +kernel
private theorem block_8913 : block 8913 = true := by decide +kernel
private theorem block_8914 : block 8914 = true := by decide +kernel
private theorem block_8915 : block 8915 = true := by decide +kernel
private theorem block_8916 : block 8916 = true := by decide +kernel
private theorem block_8917 : block 8917 = true := by decide +kernel

theorem checked_S636 (b : ℕ) (hl : 8904 ≤ b) (hh : b < 8918) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8904 ∨ b = 8905 ∨ b = 8906 ∨ b = 8907 ∨ b = 8908 ∨ b = 8909 ∨ b = 8910 ∨ b = 8911 ∨ b = 8912 ∨ b = 8913 ∨ b = 8914 ∨ b = 8915 ∨ b = 8916 ∨ b = 8917 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8904
  · exact block_8905
  · exact block_8906
  · exact block_8907
  · exact block_8908
  · exact block_8909
  · exact block_8910
  · exact block_8911
  · exact block_8912
  · exact block_8913
  · exact block_8914
  · exact block_8915
  · exact block_8916
  · exact block_8917

end BFAsymptotic.ExactNode.CachedNode22
