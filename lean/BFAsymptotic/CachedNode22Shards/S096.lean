import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1344 : block 1344 = true := by decide +kernel
private theorem block_1345 : block 1345 = true := by decide +kernel
private theorem block_1346 : block 1346 = true := by decide +kernel
private theorem block_1347 : block 1347 = true := by decide +kernel
private theorem block_1348 : block 1348 = true := by decide +kernel
private theorem block_1349 : block 1349 = true := by decide +kernel
private theorem block_1350 : block 1350 = true := by decide +kernel
private theorem block_1351 : block 1351 = true := by decide +kernel
private theorem block_1352 : block 1352 = true := by decide +kernel
private theorem block_1353 : block 1353 = true := by decide +kernel
private theorem block_1354 : block 1354 = true := by decide +kernel
private theorem block_1355 : block 1355 = true := by decide +kernel
private theorem block_1356 : block 1356 = true := by decide +kernel
private theorem block_1357 : block 1357 = true := by decide +kernel

theorem checked_S096 (b : ℕ) (hl : 1344 ≤ b) (hh : b < 1358) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1344 ∨ b = 1345 ∨ b = 1346 ∨ b = 1347 ∨ b = 1348 ∨ b = 1349 ∨ b = 1350 ∨ b = 1351 ∨ b = 1352 ∨ b = 1353 ∨ b = 1354 ∨ b = 1355 ∨ b = 1356 ∨ b = 1357 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1344
  · exact block_1345
  · exact block_1346
  · exact block_1347
  · exact block_1348
  · exact block_1349
  · exact block_1350
  · exact block_1351
  · exact block_1352
  · exact block_1353
  · exact block_1354
  · exact block_1355
  · exact block_1356
  · exact block_1357

end BFAsymptotic.ExactNode.CachedNode22
