import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1085 : block 1085 = true := by decide +kernel
private theorem block_1086 : block 1086 = true := by decide +kernel
private theorem block_1087 : block 1087 = true := by decide +kernel
private theorem block_1088 : block 1088 = true := by decide +kernel
private theorem block_1089 : block 1089 = true := by decide +kernel
private theorem block_1090 : block 1090 = true := by decide +kernel
private theorem block_1091 : block 1091 = true := by decide +kernel

theorem checked_S155 (b : ℕ) (hl : 1085 ≤ b) (hh : b < 1092) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1085 ∨ b = 1086 ∨ b = 1087 ∨ b = 1088 ∨ b = 1089 ∨ b = 1090 ∨ b = 1091 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1085
  · exact block_1086
  · exact block_1087
  · exact block_1088
  · exact block_1089
  · exact block_1090
  · exact block_1091

end BFAsymptotic.ExactNode.CachedNode15Sorted
