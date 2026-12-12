import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1183 : block 1183 = true := by decide +kernel
private theorem block_1184 : block 1184 = true := by decide +kernel
private theorem block_1185 : block 1185 = true := by decide +kernel
private theorem block_1186 : block 1186 = true := by decide +kernel
private theorem block_1187 : block 1187 = true := by decide +kernel
private theorem block_1188 : block 1188 = true := by decide +kernel
private theorem block_1189 : block 1189 = true := by decide +kernel

theorem checked_S169 (b : ℕ) (hl : 1183 ≤ b) (hh : b < 1190) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1183 ∨ b = 1184 ∨ b = 1185 ∨ b = 1186 ∨ b = 1187 ∨ b = 1188 ∨ b = 1189 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1183
  · exact block_1184
  · exact block_1185
  · exact block_1186
  · exact block_1187
  · exact block_1188
  · exact block_1189

end BFAsymptotic.ExactNode.CachedNode15Sorted
