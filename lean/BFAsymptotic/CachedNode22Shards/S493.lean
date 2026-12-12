import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6902 : block 6902 = true := by decide +kernel
private theorem block_6903 : block 6903 = true := by decide +kernel
private theorem block_6904 : block 6904 = true := by decide +kernel
private theorem block_6905 : block 6905 = true := by decide +kernel
private theorem block_6906 : block 6906 = true := by decide +kernel
private theorem block_6907 : block 6907 = true := by decide +kernel
private theorem block_6908 : block 6908 = true := by decide +kernel
private theorem block_6909 : block 6909 = true := by decide +kernel
private theorem block_6910 : block 6910 = true := by decide +kernel
private theorem block_6911 : block 6911 = true := by decide +kernel
private theorem block_6912 : block 6912 = true := by decide +kernel
private theorem block_6913 : block 6913 = true := by decide +kernel
private theorem block_6914 : block 6914 = true := by decide +kernel
private theorem block_6915 : block 6915 = true := by decide +kernel

theorem checked_S493 (b : ℕ) (hl : 6902 ≤ b) (hh : b < 6916) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6902 ∨ b = 6903 ∨ b = 6904 ∨ b = 6905 ∨ b = 6906 ∨ b = 6907 ∨ b = 6908 ∨ b = 6909 ∨ b = 6910 ∨ b = 6911 ∨ b = 6912 ∨ b = 6913 ∨ b = 6914 ∨ b = 6915 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6902
  · exact block_6903
  · exact block_6904
  · exact block_6905
  · exact block_6906
  · exact block_6907
  · exact block_6908
  · exact block_6909
  · exact block_6910
  · exact block_6911
  · exact block_6912
  · exact block_6913
  · exact block_6914
  · exact block_6915

end BFAsymptotic.ExactNode.CachedNode22
