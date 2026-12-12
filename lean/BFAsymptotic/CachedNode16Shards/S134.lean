import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1206 : block 1206 = true := by decide +kernel
private theorem block_1207 : block 1207 = true := by decide +kernel
private theorem block_1208 : block 1208 = true := by decide +kernel
private theorem block_1209 : block 1209 = true := by decide +kernel
private theorem block_1210 : block 1210 = true := by decide +kernel
private theorem block_1211 : block 1211 = true := by decide +kernel
private theorem block_1212 : block 1212 = true := by decide +kernel
private theorem block_1213 : block 1213 = true := by decide +kernel
private theorem block_1214 : block 1214 = true := by decide +kernel

theorem checked_S134 (b : ℕ) (hl : 1206 ≤ b) (hh : b < 1215) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1206 ∨ b = 1207 ∨ b = 1208 ∨ b = 1209 ∨ b = 1210 ∨ b = 1211 ∨ b = 1212 ∨ b = 1213 ∨ b = 1214 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1206
  · exact block_1207
  · exact block_1208
  · exact block_1209
  · exact block_1210
  · exact block_1211
  · exact block_1212
  · exact block_1213
  · exact block_1214

end BFAsymptotic.ExactNode.CachedNode16
