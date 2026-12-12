import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1323 : block 1323 = true := by decide +kernel
private theorem block_1324 : block 1324 = true := by decide +kernel
private theorem block_1325 : block 1325 = true := by decide +kernel
private theorem block_1326 : block 1326 = true := by decide +kernel
private theorem block_1327 : block 1327 = true := by decide +kernel
private theorem block_1328 : block 1328 = true := by decide +kernel
private theorem block_1329 : block 1329 = true := by decide +kernel
private theorem block_1330 : block 1330 = true := by decide +kernel
private theorem block_1331 : block 1331 = true := by decide +kernel

theorem checked_S147 (b : ℕ) (hl : 1323 ≤ b) (hh : b < 1332) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1323 ∨ b = 1324 ∨ b = 1325 ∨ b = 1326 ∨ b = 1327 ∨ b = 1328 ∨ b = 1329 ∨ b = 1330 ∨ b = 1331 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1323
  · exact block_1324
  · exact block_1325
  · exact block_1326
  · exact block_1327
  · exact block_1328
  · exact block_1329
  · exact block_1330
  · exact block_1331

end BFAsymptotic.ExactNode.CachedNode16
