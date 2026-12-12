import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1422 : block 1422 = true := by decide +kernel
private theorem block_1423 : block 1423 = true := by decide +kernel
private theorem block_1424 : block 1424 = true := by decide +kernel
private theorem block_1425 : block 1425 = true := by decide +kernel
private theorem block_1426 : block 1426 = true := by decide +kernel
private theorem block_1427 : block 1427 = true := by decide +kernel
private theorem block_1428 : block 1428 = true := by decide +kernel
private theorem block_1429 : block 1429 = true := by decide +kernel
private theorem block_1430 : block 1430 = true := by decide +kernel

theorem checked_S158 (b : ℕ) (hl : 1422 ≤ b) (hh : b < 1431) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1422 ∨ b = 1423 ∨ b = 1424 ∨ b = 1425 ∨ b = 1426 ∨ b = 1427 ∨ b = 1428 ∨ b = 1429 ∨ b = 1430 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1422
  · exact block_1423
  · exact block_1424
  · exact block_1425
  · exact block_1426
  · exact block_1427
  · exact block_1428
  · exact block_1429
  · exact block_1430

end BFAsymptotic.ExactNode.CachedNode16
