import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1143 : block 1143 = true := by decide +kernel
private theorem block_1144 : block 1144 = true := by decide +kernel
private theorem block_1145 : block 1145 = true := by decide +kernel
private theorem block_1146 : block 1146 = true := by decide +kernel
private theorem block_1147 : block 1147 = true := by decide +kernel
private theorem block_1148 : block 1148 = true := by decide +kernel
private theorem block_1149 : block 1149 = true := by decide +kernel
private theorem block_1150 : block 1150 = true := by decide +kernel
private theorem block_1151 : block 1151 = true := by decide +kernel

theorem checked_S127 (b : ℕ) (hl : 1143 ≤ b) (hh : b < 1152) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1143 ∨ b = 1144 ∨ b = 1145 ∨ b = 1146 ∨ b = 1147 ∨ b = 1148 ∨ b = 1149 ∨ b = 1150 ∨ b = 1151 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1143
  · exact block_1144
  · exact block_1145
  · exact block_1146
  · exact block_1147
  · exact block_1148
  · exact block_1149
  · exact block_1150
  · exact block_1151

end BFAsymptotic.ExactNode.CachedNode16
