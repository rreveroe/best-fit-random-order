import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_900 : block 900 = true := by decide +kernel
private theorem block_901 : block 901 = true := by decide +kernel
private theorem block_902 : block 902 = true := by decide +kernel
private theorem block_903 : block 903 = true := by decide +kernel
private theorem block_904 : block 904 = true := by decide +kernel
private theorem block_905 : block 905 = true := by decide +kernel
private theorem block_906 : block 906 = true := by decide +kernel
private theorem block_907 : block 907 = true := by decide +kernel
private theorem block_908 : block 908 = true := by decide +kernel
private theorem block_909 : block 909 = true := by decide +kernel

theorem checked_S090 (b : ℕ) (hl : 900 ≤ b) (hh : b < 910) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 900 ∨ b = 901 ∨ b = 902 ∨ b = 903 ∨ b = 904 ∨ b = 905 ∨ b = 906 ∨ b = 907 ∨ b = 908 ∨ b = 909 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_900
  · exact block_901
  · exact block_902
  · exact block_903
  · exact block_904
  · exact block_905
  · exact block_906
  · exact block_907
  · exact block_908
  · exact block_909

end BFAsymptotic.ExactNode.CachedNode11
