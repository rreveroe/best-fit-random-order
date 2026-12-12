import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1064 : block 1064 = true := by decide +kernel
private theorem block_1065 : block 1065 = true := by decide +kernel
private theorem block_1066 : block 1066 = true := by decide +kernel
private theorem block_1067 : block 1067 = true := by decide +kernel
private theorem block_1068 : block 1068 = true := by decide +kernel
private theorem block_1069 : block 1069 = true := by decide +kernel
private theorem block_1070 : block 1070 = true := by decide +kernel
private theorem block_1071 : block 1071 = true := by decide +kernel
private theorem block_1072 : block 1072 = true := by decide +kernel
private theorem block_1073 : block 1073 = true := by decide +kernel
private theorem block_1074 : block 1074 = true := by decide +kernel
private theorem block_1075 : block 1075 = true := by decide +kernel
private theorem block_1076 : block 1076 = true := by decide +kernel
private theorem block_1077 : block 1077 = true := by decide +kernel

theorem checked_S076 (b : ℕ) (hl : 1064 ≤ b) (hh : b < 1078) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1064 ∨ b = 1065 ∨ b = 1066 ∨ b = 1067 ∨ b = 1068 ∨ b = 1069 ∨ b = 1070 ∨ b = 1071 ∨ b = 1072 ∨ b = 1073 ∨ b = 1074 ∨ b = 1075 ∨ b = 1076 ∨ b = 1077 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1064
  · exact block_1065
  · exact block_1066
  · exact block_1067
  · exact block_1068
  · exact block_1069
  · exact block_1070
  · exact block_1071
  · exact block_1072
  · exact block_1073
  · exact block_1074
  · exact block_1075
  · exact block_1076
  · exact block_1077

end BFAsymptotic.ExactNode.CachedNode22
