import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1350 : block 1350 = true := by decide +kernel
private theorem block_1351 : block 1351 = true := by decide +kernel
private theorem block_1352 : block 1352 = true := by decide +kernel
private theorem block_1353 : block 1353 = true := by decide +kernel
private theorem block_1354 : block 1354 = true := by decide +kernel
private theorem block_1355 : block 1355 = true := by decide +kernel
private theorem block_1356 : block 1356 = true := by decide +kernel
private theorem block_1357 : block 1357 = true := by decide +kernel
private theorem block_1358 : block 1358 = true := by decide +kernel
private theorem block_1359 : block 1359 = true := by decide +kernel

theorem checked_S135 (b : ℕ) (hl : 1350 ≤ b) (hh : b < 1360) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 1350 ∨ b = 1351 ∨ b = 1352 ∨ b = 1353 ∨ b = 1354 ∨ b = 1355 ∨ b = 1356 ∨ b = 1357 ∨ b = 1358 ∨ b = 1359 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1350
  · exact block_1351
  · exact block_1352
  · exact block_1353
  · exact block_1354
  · exact block_1355
  · exact block_1356
  · exact block_1357
  · exact block_1358
  · exact block_1359

end BFAsymptotic.ExactNode.CachedNode12
