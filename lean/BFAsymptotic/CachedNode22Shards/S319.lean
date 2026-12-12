import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4466 : block 4466 = true := by decide +kernel
private theorem block_4467 : block 4467 = true := by decide +kernel
private theorem block_4468 : block 4468 = true := by decide +kernel
private theorem block_4469 : block 4469 = true := by decide +kernel
private theorem block_4470 : block 4470 = true := by decide +kernel
private theorem block_4471 : block 4471 = true := by decide +kernel
private theorem block_4472 : block 4472 = true := by decide +kernel
private theorem block_4473 : block 4473 = true := by decide +kernel
private theorem block_4474 : block 4474 = true := by decide +kernel
private theorem block_4475 : block 4475 = true := by decide +kernel
private theorem block_4476 : block 4476 = true := by decide +kernel
private theorem block_4477 : block 4477 = true := by decide +kernel
private theorem block_4478 : block 4478 = true := by decide +kernel
private theorem block_4479 : block 4479 = true := by decide +kernel

theorem checked_S319 (b : ℕ) (hl : 4466 ≤ b) (hh : b < 4480) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4466 ∨ b = 4467 ∨ b = 4468 ∨ b = 4469 ∨ b = 4470 ∨ b = 4471 ∨ b = 4472 ∨ b = 4473 ∨ b = 4474 ∨ b = 4475 ∨ b = 4476 ∨ b = 4477 ∨ b = 4478 ∨ b = 4479 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4466
  · exact block_4467
  · exact block_4468
  · exact block_4469
  · exact block_4470
  · exact block_4471
  · exact block_4472
  · exact block_4473
  · exact block_4474
  · exact block_4475
  · exact block_4476
  · exact block_4477
  · exact block_4478
  · exact block_4479

end BFAsymptotic.ExactNode.CachedNode22
