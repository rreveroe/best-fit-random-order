import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1260 : block 1260 = true := by decide +kernel
private theorem block_1261 : block 1261 = true := by decide +kernel
private theorem block_1262 : block 1262 = true := by decide +kernel
private theorem block_1263 : block 1263 = true := by decide +kernel
private theorem block_1264 : block 1264 = true := by decide +kernel
private theorem block_1265 : block 1265 = true := by decide +kernel
private theorem block_1266 : block 1266 = true := by decide +kernel
private theorem block_1267 : block 1267 = true := by decide +kernel
private theorem block_1268 : block 1268 = true := by decide +kernel
private theorem block_1269 : block 1269 = true := by decide +kernel

theorem checked_S126 (b : ℕ) (hl : 1260 ≤ b) (hh : b < 1270) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 1260 ∨ b = 1261 ∨ b = 1262 ∨ b = 1263 ∨ b = 1264 ∨ b = 1265 ∨ b = 1266 ∨ b = 1267 ∨ b = 1268 ∨ b = 1269 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1260
  · exact block_1261
  · exact block_1262
  · exact block_1263
  · exact block_1264
  · exact block_1265
  · exact block_1266
  · exact block_1267
  · exact block_1268
  · exact block_1269

end BFAsymptotic.ExactNode.CachedNode11
