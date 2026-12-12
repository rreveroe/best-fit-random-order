import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_904 : block 904 = true := by decide +kernel
private theorem block_905 : block 905 = true := by decide +kernel
private theorem block_906 : block 906 = true := by decide +kernel
private theorem block_907 : block 907 = true := by decide +kernel
private theorem block_908 : block 908 = true := by decide +kernel
private theorem block_909 : block 909 = true := by decide +kernel
private theorem block_910 : block 910 = true := by decide +kernel
private theorem block_911 : block 911 = true := by decide +kernel

theorem checked_S113 (b : ℕ) (hl : 904 ≤ b) (hh : b < 912) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 904 ∨ b = 905 ∨ b = 906 ∨ b = 907 ∨ b = 908 ∨ b = 909 ∨ b = 910 ∨ b = 911 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_904
  · exact block_905
  · exact block_906
  · exact block_907
  · exact block_908
  · exact block_909
  · exact block_910
  · exact block_911

end BFAsymptotic.ExactNode.CachedNode10
