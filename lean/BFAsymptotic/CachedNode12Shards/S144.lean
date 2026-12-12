import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1440 : block 1440 = true := by decide +kernel
private theorem block_1441 : block 1441 = true := by decide +kernel
private theorem block_1442 : block 1442 = true := by decide +kernel
private theorem block_1443 : block 1443 = true := by decide +kernel
private theorem block_1444 : block 1444 = true := by decide +kernel
private theorem block_1445 : block 1445 = true := by decide +kernel
private theorem block_1446 : block 1446 = true := by decide +kernel
private theorem block_1447 : block 1447 = true := by decide +kernel
private theorem block_1448 : block 1448 = true := by decide +kernel
private theorem block_1449 : block 1449 = true := by decide +kernel

theorem checked_S144 (b : ℕ) (hl : 1440 ≤ b) (hh : b < 1450) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 1440 ∨ b = 1441 ∨ b = 1442 ∨ b = 1443 ∨ b = 1444 ∨ b = 1445 ∨ b = 1446 ∨ b = 1447 ∨ b = 1448 ∨ b = 1449 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1440
  · exact block_1441
  · exact block_1442
  · exact block_1443
  · exact block_1444
  · exact block_1445
  · exact block_1446
  · exact block_1447
  · exact block_1448
  · exact block_1449

end BFAsymptotic.ExactNode.CachedNode12
