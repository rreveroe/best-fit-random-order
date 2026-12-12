import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4452 : block 4452 = true := by decide +kernel
private theorem block_4453 : block 4453 = true := by decide +kernel
private theorem block_4454 : block 4454 = true := by decide +kernel
private theorem block_4455 : block 4455 = true := by decide +kernel
private theorem block_4456 : block 4456 = true := by decide +kernel
private theorem block_4457 : block 4457 = true := by decide +kernel
private theorem block_4458 : block 4458 = true := by decide +kernel
private theorem block_4459 : block 4459 = true := by decide +kernel
private theorem block_4460 : block 4460 = true := by decide +kernel
private theorem block_4461 : block 4461 = true := by decide +kernel
private theorem block_4462 : block 4462 = true := by decide +kernel
private theorem block_4463 : block 4463 = true := by decide +kernel
private theorem block_4464 : block 4464 = true := by decide +kernel
private theorem block_4465 : block 4465 = true := by decide +kernel

theorem checked_S318 (b : ℕ) (hl : 4452 ≤ b) (hh : b < 4466) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4452 ∨ b = 4453 ∨ b = 4454 ∨ b = 4455 ∨ b = 4456 ∨ b = 4457 ∨ b = 4458 ∨ b = 4459 ∨ b = 4460 ∨ b = 4461 ∨ b = 4462 ∨ b = 4463 ∨ b = 4464 ∨ b = 4465 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4452
  · exact block_4453
  · exact block_4454
  · exact block_4455
  · exact block_4456
  · exact block_4457
  · exact block_4458
  · exact block_4459
  · exact block_4460
  · exact block_4461
  · exact block_4462
  · exact block_4463
  · exact block_4464
  · exact block_4465

end BFAsymptotic.ExactNode.CachedNode22
