import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1188 : block 1188 = true := by decide +kernel
private theorem block_1189 : block 1189 = true := by decide +kernel
private theorem block_1190 : block 1190 = true := by decide +kernel
private theorem block_1191 : block 1191 = true := by decide +kernel
private theorem block_1192 : block 1192 = true := by decide +kernel
private theorem block_1193 : block 1193 = true := by decide +kernel
private theorem block_1194 : block 1194 = true := by decide +kernel
private theorem block_1195 : block 1195 = true := by decide +kernel
private theorem block_1196 : block 1196 = true := by decide +kernel

theorem checked_S132 (b : ℕ) (hl : 1188 ≤ b) (hh : b < 1197) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1188 ∨ b = 1189 ∨ b = 1190 ∨ b = 1191 ∨ b = 1192 ∨ b = 1193 ∨ b = 1194 ∨ b = 1195 ∨ b = 1196 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1188
  · exact block_1189
  · exact block_1190
  · exact block_1191
  · exact block_1192
  · exact block_1193
  · exact block_1194
  · exact block_1195
  · exact block_1196

end BFAsymptotic.ExactNode.CachedNode16
