import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1140 : block 1140 = true := by decide +kernel
private theorem block_1141 : block 1141 = true := by decide +kernel
private theorem block_1142 : block 1142 = true := by decide +kernel
private theorem block_1143 : block 1143 = true := by decide +kernel
private theorem block_1144 : block 1144 = true := by decide +kernel
private theorem block_1145 : block 1145 = true := by decide +kernel
private theorem block_1146 : block 1146 = true := by decide +kernel
private theorem block_1147 : block 1147 = true := by decide +kernel
private theorem block_1148 : block 1148 = true := by decide +kernel
private theorem block_1149 : block 1149 = true := by decide +kernel

theorem checked_S114 (b : ℕ) (hl : 1140 ≤ b) (hh : b < 1150) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 1140 ∨ b = 1141 ∨ b = 1142 ∨ b = 1143 ∨ b = 1144 ∨ b = 1145 ∨ b = 1146 ∨ b = 1147 ∨ b = 1148 ∨ b = 1149 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1140
  · exact block_1141
  · exact block_1142
  · exact block_1143
  · exact block_1144
  · exact block_1145
  · exact block_1146
  · exact block_1147
  · exact block_1148
  · exact block_1149

end BFAsymptotic.ExactNode.CachedNode11
