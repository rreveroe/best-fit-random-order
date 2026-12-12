import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1080 : block 1080 = true := by decide +kernel
private theorem block_1081 : block 1081 = true := by decide +kernel
private theorem block_1082 : block 1082 = true := by decide +kernel
private theorem block_1083 : block 1083 = true := by decide +kernel
private theorem block_1084 : block 1084 = true := by decide +kernel
private theorem block_1085 : block 1085 = true := by decide +kernel
private theorem block_1086 : block 1086 = true := by decide +kernel
private theorem block_1087 : block 1087 = true := by decide +kernel

theorem checked_S135 (b : ℕ) (hl : 1080 ≤ b) (hh : b < 1088) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 1080 ∨ b = 1081 ∨ b = 1082 ∨ b = 1083 ∨ b = 1084 ∨ b = 1085 ∨ b = 1086 ∨ b = 1087 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1080
  · exact block_1081
  · exact block_1082
  · exact block_1083
  · exact block_1084
  · exact block_1085
  · exact block_1086
  · exact block_1087

end BFAsymptotic.ExactNode.CachedNode10
