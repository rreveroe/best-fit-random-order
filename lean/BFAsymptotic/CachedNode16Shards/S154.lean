import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1386 : block 1386 = true := by decide +kernel
private theorem block_1387 : block 1387 = true := by decide +kernel
private theorem block_1388 : block 1388 = true := by decide +kernel
private theorem block_1389 : block 1389 = true := by decide +kernel
private theorem block_1390 : block 1390 = true := by decide +kernel
private theorem block_1391 : block 1391 = true := by decide +kernel
private theorem block_1392 : block 1392 = true := by decide +kernel
private theorem block_1393 : block 1393 = true := by decide +kernel
private theorem block_1394 : block 1394 = true := by decide +kernel

theorem checked_S154 (b : ℕ) (hl : 1386 ≤ b) (hh : b < 1395) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1386 ∨ b = 1387 ∨ b = 1388 ∨ b = 1389 ∨ b = 1390 ∨ b = 1391 ∨ b = 1392 ∨ b = 1393 ∨ b = 1394 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1386
  · exact block_1387
  · exact block_1388
  · exact block_1389
  · exact block_1390
  · exact block_1391
  · exact block_1392
  · exact block_1393
  · exact block_1394

end BFAsymptotic.ExactNode.CachedNode16
