import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5894 : block 5894 = true := by decide +kernel
private theorem block_5895 : block 5895 = true := by decide +kernel
private theorem block_5896 : block 5896 = true := by decide +kernel
private theorem block_5897 : block 5897 = true := by decide +kernel
private theorem block_5898 : block 5898 = true := by decide +kernel
private theorem block_5899 : block 5899 = true := by decide +kernel
private theorem block_5900 : block 5900 = true := by decide +kernel
private theorem block_5901 : block 5901 = true := by decide +kernel
private theorem block_5902 : block 5902 = true := by decide +kernel
private theorem block_5903 : block 5903 = true := by decide +kernel
private theorem block_5904 : block 5904 = true := by decide +kernel
private theorem block_5905 : block 5905 = true := by decide +kernel
private theorem block_5906 : block 5906 = true := by decide +kernel
private theorem block_5907 : block 5907 = true := by decide +kernel

theorem checked_S421 (b : ℕ) (hl : 5894 ≤ b) (hh : b < 5908) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5894 ∨ b = 5895 ∨ b = 5896 ∨ b = 5897 ∨ b = 5898 ∨ b = 5899 ∨ b = 5900 ∨ b = 5901 ∨ b = 5902 ∨ b = 5903 ∨ b = 5904 ∨ b = 5905 ∨ b = 5906 ∨ b = 5907 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5894
  · exact block_5895
  · exact block_5896
  · exact block_5897
  · exact block_5898
  · exact block_5899
  · exact block_5900
  · exact block_5901
  · exact block_5902
  · exact block_5903
  · exact block_5904
  · exact block_5905
  · exact block_5906
  · exact block_5907

end BFAsymptotic.ExactNode.CachedNode22
