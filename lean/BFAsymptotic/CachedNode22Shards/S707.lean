import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9898 : block 9898 = true := by decide +kernel
private theorem block_9899 : block 9899 = true := by decide +kernel
private theorem block_9900 : block 9900 = true := by decide +kernel
private theorem block_9901 : block 9901 = true := by decide +kernel
private theorem block_9902 : block 9902 = true := by decide +kernel
private theorem block_9903 : block 9903 = true := by decide +kernel
private theorem block_9904 : block 9904 = true := by decide +kernel
private theorem block_9905 : block 9905 = true := by decide +kernel
private theorem block_9906 : block 9906 = true := by decide +kernel
private theorem block_9907 : block 9907 = true := by decide +kernel
private theorem block_9908 : block 9908 = true := by decide +kernel
private theorem block_9909 : block 9909 = true := by decide +kernel
private theorem block_9910 : block 9910 = true := by decide +kernel
private theorem block_9911 : block 9911 = true := by decide +kernel

theorem checked_S707 (b : ℕ) (hl : 9898 ≤ b) (hh : b < 9912) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9898 ∨ b = 9899 ∨ b = 9900 ∨ b = 9901 ∨ b = 9902 ∨ b = 9903 ∨ b = 9904 ∨ b = 9905 ∨ b = 9906 ∨ b = 9907 ∨ b = 9908 ∨ b = 9909 ∨ b = 9910 ∨ b = 9911 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9898
  · exact block_9899
  · exact block_9900
  · exact block_9901
  · exact block_9902
  · exact block_9903
  · exact block_9904
  · exact block_9905
  · exact block_9906
  · exact block_9907
  · exact block_9908
  · exact block_9909
  · exact block_9910
  · exact block_9911

end BFAsymptotic.ExactNode.CachedNode22
