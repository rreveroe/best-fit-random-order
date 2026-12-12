import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1062 : block 1062 = true := by decide +kernel
private theorem block_1063 : block 1063 = true := by decide +kernel
private theorem block_1064 : block 1064 = true := by decide +kernel
private theorem block_1065 : block 1065 = true := by decide +kernel
private theorem block_1066 : block 1066 = true := by decide +kernel
private theorem block_1067 : block 1067 = true := by decide +kernel
private theorem block_1068 : block 1068 = true := by decide +kernel
private theorem block_1069 : block 1069 = true := by decide +kernel
private theorem block_1070 : block 1070 = true := by decide +kernel

theorem checked_S118 (b : ℕ) (hl : 1062 ≤ b) (hh : b < 1071) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1062 ∨ b = 1063 ∨ b = 1064 ∨ b = 1065 ∨ b = 1066 ∨ b = 1067 ∨ b = 1068 ∨ b = 1069 ∨ b = 1070 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1062
  · exact block_1063
  · exact block_1064
  · exact block_1065
  · exact block_1066
  · exact block_1067
  · exact block_1068
  · exact block_1069
  · exact block_1070

end BFAsymptotic.ExactNode.CachedNode16
