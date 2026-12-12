import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3429 : block 3429 = true := by decide +kernel
private theorem block_3430 : block 3430 = true := by decide +kernel
private theorem block_3431 : block 3431 = true := by decide +kernel
private theorem block_3432 : block 3432 = true := by decide +kernel
private theorem block_3433 : block 3433 = true := by decide +kernel
private theorem block_3434 : block 3434 = true := by decide +kernel
private theorem block_3435 : block 3435 = true := by decide +kernel
private theorem block_3436 : block 3436 = true := by decide +kernel
private theorem block_3437 : block 3437 = true := by decide +kernel

theorem checked_S381 (b : ℕ) (hl : 3429 ≤ b) (hh : b < 3438) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3429 ∨ b = 3430 ∨ b = 3431 ∨ b = 3432 ∨ b = 3433 ∨ b = 3434 ∨ b = 3435 ∨ b = 3436 ∨ b = 3437 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3429
  · exact block_3430
  · exact block_3431
  · exact block_3432
  · exact block_3433
  · exact block_3434
  · exact block_3435
  · exact block_3436
  · exact block_3437

end BFAsymptotic.ExactNode.CachedNode16
