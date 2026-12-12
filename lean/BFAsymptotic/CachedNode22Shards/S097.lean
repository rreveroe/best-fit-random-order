import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1358 : block 1358 = true := by decide +kernel
private theorem block_1359 : block 1359 = true := by decide +kernel
private theorem block_1360 : block 1360 = true := by decide +kernel
private theorem block_1361 : block 1361 = true := by decide +kernel
private theorem block_1362 : block 1362 = true := by decide +kernel
private theorem block_1363 : block 1363 = true := by decide +kernel
private theorem block_1364 : block 1364 = true := by decide +kernel
private theorem block_1365 : block 1365 = true := by decide +kernel
private theorem block_1366 : block 1366 = true := by decide +kernel
private theorem block_1367 : block 1367 = true := by decide +kernel
private theorem block_1368 : block 1368 = true := by decide +kernel
private theorem block_1369 : block 1369 = true := by decide +kernel
private theorem block_1370 : block 1370 = true := by decide +kernel
private theorem block_1371 : block 1371 = true := by decide +kernel

theorem checked_S097 (b : ℕ) (hl : 1358 ≤ b) (hh : b < 1372) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1358 ∨ b = 1359 ∨ b = 1360 ∨ b = 1361 ∨ b = 1362 ∨ b = 1363 ∨ b = 1364 ∨ b = 1365 ∨ b = 1366 ∨ b = 1367 ∨ b = 1368 ∨ b = 1369 ∨ b = 1370 ∨ b = 1371 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1358
  · exact block_1359
  · exact block_1360
  · exact block_1361
  · exact block_1362
  · exact block_1363
  · exact block_1364
  · exact block_1365
  · exact block_1366
  · exact block_1367
  · exact block_1368
  · exact block_1369
  · exact block_1370
  · exact block_1371

end BFAsymptotic.ExactNode.CachedNode22
