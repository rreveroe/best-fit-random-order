import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3430 : block 3430 = true := by decide +kernel
private theorem block_3431 : block 3431 = true := by decide +kernel
private theorem block_3432 : block 3432 = true := by decide +kernel
private theorem block_3433 : block 3433 = true := by decide +kernel
private theorem block_3434 : block 3434 = true := by decide +kernel
private theorem block_3435 : block 3435 = true := by decide +kernel
private theorem block_3436 : block 3436 = true := by decide +kernel
private theorem block_3437 : block 3437 = true := by decide +kernel
private theorem block_3438 : block 3438 = true := by decide +kernel
private theorem block_3439 : block 3439 = true := by decide +kernel
private theorem block_3440 : block 3440 = true := by decide +kernel
private theorem block_3441 : block 3441 = true := by decide +kernel
private theorem block_3442 : block 3442 = true := by decide +kernel
private theorem block_3443 : block 3443 = true := by decide +kernel

theorem checked_S245 (b : ℕ) (hl : 3430 ≤ b) (hh : b < 3444) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3430 ∨ b = 3431 ∨ b = 3432 ∨ b = 3433 ∨ b = 3434 ∨ b = 3435 ∨ b = 3436 ∨ b = 3437 ∨ b = 3438 ∨ b = 3439 ∨ b = 3440 ∨ b = 3441 ∨ b = 3442 ∨ b = 3443 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3430
  · exact block_3431
  · exact block_3432
  · exact block_3433
  · exact block_3434
  · exact block_3435
  · exact block_3436
  · exact block_3437
  · exact block_3438
  · exact block_3439
  · exact block_3440
  · exact block_3441
  · exact block_3442
  · exact block_3443

end BFAsymptotic.ExactNode.CachedNode22
