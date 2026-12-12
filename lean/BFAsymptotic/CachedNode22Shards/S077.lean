import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1078 : block 1078 = true := by decide +kernel
private theorem block_1079 : block 1079 = true := by decide +kernel
private theorem block_1080 : block 1080 = true := by decide +kernel
private theorem block_1081 : block 1081 = true := by decide +kernel
private theorem block_1082 : block 1082 = true := by decide +kernel
private theorem block_1083 : block 1083 = true := by decide +kernel
private theorem block_1084 : block 1084 = true := by decide +kernel
private theorem block_1085 : block 1085 = true := by decide +kernel
private theorem block_1086 : block 1086 = true := by decide +kernel
private theorem block_1087 : block 1087 = true := by decide +kernel
private theorem block_1088 : block 1088 = true := by decide +kernel
private theorem block_1089 : block 1089 = true := by decide +kernel
private theorem block_1090 : block 1090 = true := by decide +kernel
private theorem block_1091 : block 1091 = true := by decide +kernel

theorem checked_S077 (b : ℕ) (hl : 1078 ≤ b) (hh : b < 1092) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1078 ∨ b = 1079 ∨ b = 1080 ∨ b = 1081 ∨ b = 1082 ∨ b = 1083 ∨ b = 1084 ∨ b = 1085 ∨ b = 1086 ∨ b = 1087 ∨ b = 1088 ∨ b = 1089 ∨ b = 1090 ∨ b = 1091 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1078
  · exact block_1079
  · exact block_1080
  · exact block_1081
  · exact block_1082
  · exact block_1083
  · exact block_1084
  · exact block_1085
  · exact block_1086
  · exact block_1087
  · exact block_1088
  · exact block_1089
  · exact block_1090
  · exact block_1091

end BFAsymptotic.ExactNode.CachedNode22
