import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10430 : block 10430 = true := by decide +kernel
private theorem block_10431 : block 10431 = true := by decide +kernel
private theorem block_10432 : block 10432 = true := by decide +kernel
private theorem block_10433 : block 10433 = true := by decide +kernel
private theorem block_10434 : block 10434 = true := by decide +kernel
private theorem block_10435 : block 10435 = true := by decide +kernel
private theorem block_10436 : block 10436 = true := by decide +kernel
private theorem block_10437 : block 10437 = true := by decide +kernel
private theorem block_10438 : block 10438 = true := by decide +kernel
private theorem block_10439 : block 10439 = true := by decide +kernel
private theorem block_10440 : block 10440 = true := by decide +kernel
private theorem block_10441 : block 10441 = true := by decide +kernel
private theorem block_10442 : block 10442 = true := by decide +kernel
private theorem block_10443 : block 10443 = true := by decide +kernel

theorem checked_S745 (b : ℕ) (hl : 10430 ≤ b) (hh : b < 10444) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10430 ∨ b = 10431 ∨ b = 10432 ∨ b = 10433 ∨ b = 10434 ∨ b = 10435 ∨ b = 10436 ∨ b = 10437 ∨ b = 10438 ∨ b = 10439 ∨ b = 10440 ∨ b = 10441 ∨ b = 10442 ∨ b = 10443 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10430
  · exact block_10431
  · exact block_10432
  · exact block_10433
  · exact block_10434
  · exact block_10435
  · exact block_10436
  · exact block_10437
  · exact block_10438
  · exact block_10439
  · exact block_10440
  · exact block_10441
  · exact block_10442
  · exact block_10443

end BFAsymptotic.ExactNode.CachedNode22
