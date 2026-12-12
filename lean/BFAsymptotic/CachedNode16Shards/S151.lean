import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1359 : block 1359 = true := by decide +kernel
private theorem block_1360 : block 1360 = true := by decide +kernel
private theorem block_1361 : block 1361 = true := by decide +kernel
private theorem block_1362 : block 1362 = true := by decide +kernel
private theorem block_1363 : block 1363 = true := by decide +kernel
private theorem block_1364 : block 1364 = true := by decide +kernel
private theorem block_1365 : block 1365 = true := by decide +kernel
private theorem block_1366 : block 1366 = true := by decide +kernel
private theorem block_1367 : block 1367 = true := by decide +kernel

theorem checked_S151 (b : ℕ) (hl : 1359 ≤ b) (hh : b < 1368) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1359 ∨ b = 1360 ∨ b = 1361 ∨ b = 1362 ∨ b = 1363 ∨ b = 1364 ∨ b = 1365 ∨ b = 1366 ∨ b = 1367 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1359
  · exact block_1360
  · exact block_1361
  · exact block_1362
  · exact block_1363
  · exact block_1364
  · exact block_1365
  · exact block_1366
  · exact block_1367

end BFAsymptotic.ExactNode.CachedNode16
