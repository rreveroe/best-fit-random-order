import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3444 : block 3444 = true := by decide +kernel
private theorem block_3445 : block 3445 = true := by decide +kernel
private theorem block_3446 : block 3446 = true := by decide +kernel
private theorem block_3447 : block 3447 = true := by decide +kernel
private theorem block_3448 : block 3448 = true := by decide +kernel
private theorem block_3449 : block 3449 = true := by decide +kernel
private theorem block_3450 : block 3450 = true := by decide +kernel
private theorem block_3451 : block 3451 = true := by decide +kernel
private theorem block_3452 : block 3452 = true := by decide +kernel
private theorem block_3453 : block 3453 = true := by decide +kernel
private theorem block_3454 : block 3454 = true := by decide +kernel
private theorem block_3455 : block 3455 = true := by decide +kernel
private theorem block_3456 : block 3456 = true := by decide +kernel
private theorem block_3457 : block 3457 = true := by decide +kernel

theorem checked_S246 (b : ℕ) (hl : 3444 ≤ b) (hh : b < 3458) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3444 ∨ b = 3445 ∨ b = 3446 ∨ b = 3447 ∨ b = 3448 ∨ b = 3449 ∨ b = 3450 ∨ b = 3451 ∨ b = 3452 ∨ b = 3453 ∨ b = 3454 ∨ b = 3455 ∨ b = 3456 ∨ b = 3457 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3444
  · exact block_3445
  · exact block_3446
  · exact block_3447
  · exact block_3448
  · exact block_3449
  · exact block_3450
  · exact block_3451
  · exact block_3452
  · exact block_3453
  · exact block_3454
  · exact block_3455
  · exact block_3456
  · exact block_3457

end BFAsymptotic.ExactNode.CachedNode22
