import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1341 : block 1341 = true := by decide +kernel
private theorem block_1342 : block 1342 = true := by decide +kernel
private theorem block_1343 : block 1343 = true := by decide +kernel
private theorem block_1344 : block 1344 = true := by decide +kernel
private theorem block_1345 : block 1345 = true := by decide +kernel
private theorem block_1346 : block 1346 = true := by decide +kernel
private theorem block_1347 : block 1347 = true := by decide +kernel
private theorem block_1348 : block 1348 = true := by decide +kernel
private theorem block_1349 : block 1349 = true := by decide +kernel

theorem checked_S149 (b : ℕ) (hl : 1341 ≤ b) (hh : b < 1350) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1341 ∨ b = 1342 ∨ b = 1343 ∨ b = 1344 ∨ b = 1345 ∨ b = 1346 ∨ b = 1347 ∨ b = 1348 ∨ b = 1349 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1341
  · exact block_1342
  · exact block_1343
  · exact block_1344
  · exact block_1345
  · exact block_1346
  · exact block_1347
  · exact block_1348
  · exact block_1349

end BFAsymptotic.ExactNode.CachedNode16
