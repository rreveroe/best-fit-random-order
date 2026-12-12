import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1420 : block 1420 = true := by decide +kernel
private theorem block_1421 : block 1421 = true := by decide +kernel
private theorem block_1422 : block 1422 = true := by decide +kernel
private theorem block_1423 : block 1423 = true := by decide +kernel
private theorem block_1424 : block 1424 = true := by decide +kernel
private theorem block_1425 : block 1425 = true := by decide +kernel
private theorem block_1426 : block 1426 = true := by decide +kernel
private theorem block_1427 : block 1427 = true := by decide +kernel
private theorem block_1428 : block 1428 = true := by decide +kernel
private theorem block_1429 : block 1429 = true := by decide +kernel

theorem checked_S142 (b : ℕ) (hl : 1420 ≤ b) (hh : b < 1430) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 1420 ∨ b = 1421 ∨ b = 1422 ∨ b = 1423 ∨ b = 1424 ∨ b = 1425 ∨ b = 1426 ∨ b = 1427 ∨ b = 1428 ∨ b = 1429 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1420
  · exact block_1421
  · exact block_1422
  · exact block_1423
  · exact block_1424
  · exact block_1425
  · exact block_1426
  · exact block_1427
  · exact block_1428
  · exact block_1429

end BFAsymptotic.ExactNode.CachedNode11
