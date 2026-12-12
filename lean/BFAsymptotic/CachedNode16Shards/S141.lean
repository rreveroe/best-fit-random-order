import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1269 : block 1269 = true := by decide +kernel
private theorem block_1270 : block 1270 = true := by decide +kernel
private theorem block_1271 : block 1271 = true := by decide +kernel
private theorem block_1272 : block 1272 = true := by decide +kernel
private theorem block_1273 : block 1273 = true := by decide +kernel
private theorem block_1274 : block 1274 = true := by decide +kernel
private theorem block_1275 : block 1275 = true := by decide +kernel
private theorem block_1276 : block 1276 = true := by decide +kernel
private theorem block_1277 : block 1277 = true := by decide +kernel

theorem checked_S141 (b : ℕ) (hl : 1269 ≤ b) (hh : b < 1278) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1269 ∨ b = 1270 ∨ b = 1271 ∨ b = 1272 ∨ b = 1273 ∨ b = 1274 ∨ b = 1275 ∨ b = 1276 ∨ b = 1277 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1269
  · exact block_1270
  · exact block_1271
  · exact block_1272
  · exact block_1273
  · exact block_1274
  · exact block_1275
  · exact block_1276
  · exact block_1277

end BFAsymptotic.ExactNode.CachedNode16
