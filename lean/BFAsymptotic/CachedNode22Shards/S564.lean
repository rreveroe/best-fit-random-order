import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7896 : block 7896 = true := by decide +kernel
private theorem block_7897 : block 7897 = true := by decide +kernel
private theorem block_7898 : block 7898 = true := by decide +kernel
private theorem block_7899 : block 7899 = true := by decide +kernel
private theorem block_7900 : block 7900 = true := by decide +kernel
private theorem block_7901 : block 7901 = true := by decide +kernel
private theorem block_7902 : block 7902 = true := by decide +kernel
private theorem block_7903 : block 7903 = true := by decide +kernel
private theorem block_7904 : block 7904 = true := by decide +kernel
private theorem block_7905 : block 7905 = true := by decide +kernel
private theorem block_7906 : block 7906 = true := by decide +kernel
private theorem block_7907 : block 7907 = true := by decide +kernel
private theorem block_7908 : block 7908 = true := by decide +kernel
private theorem block_7909 : block 7909 = true := by decide +kernel

theorem checked_S564 (b : ℕ) (hl : 7896 ≤ b) (hh : b < 7910) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7896 ∨ b = 7897 ∨ b = 7898 ∨ b = 7899 ∨ b = 7900 ∨ b = 7901 ∨ b = 7902 ∨ b = 7903 ∨ b = 7904 ∨ b = 7905 ∨ b = 7906 ∨ b = 7907 ∨ b = 7908 ∨ b = 7909 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7896
  · exact block_7897
  · exact block_7898
  · exact block_7899
  · exact block_7900
  · exact block_7901
  · exact block_7902
  · exact block_7903
  · exact block_7904
  · exact block_7905
  · exact block_7906
  · exact block_7907
  · exact block_7908
  · exact block_7909

end BFAsymptotic.ExactNode.CachedNode22
