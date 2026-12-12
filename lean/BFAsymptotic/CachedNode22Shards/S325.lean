import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4550 : block 4550 = true := by decide +kernel
private theorem block_4551 : block 4551 = true := by decide +kernel
private theorem block_4552 : block 4552 = true := by decide +kernel
private theorem block_4553 : block 4553 = true := by decide +kernel
private theorem block_4554 : block 4554 = true := by decide +kernel
private theorem block_4555 : block 4555 = true := by decide +kernel
private theorem block_4556 : block 4556 = true := by decide +kernel
private theorem block_4557 : block 4557 = true := by decide +kernel
private theorem block_4558 : block 4558 = true := by decide +kernel
private theorem block_4559 : block 4559 = true := by decide +kernel
private theorem block_4560 : block 4560 = true := by decide +kernel
private theorem block_4561 : block 4561 = true := by decide +kernel
private theorem block_4562 : block 4562 = true := by decide +kernel
private theorem block_4563 : block 4563 = true := by decide +kernel

theorem checked_S325 (b : ℕ) (hl : 4550 ≤ b) (hh : b < 4564) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4550 ∨ b = 4551 ∨ b = 4552 ∨ b = 4553 ∨ b = 4554 ∨ b = 4555 ∨ b = 4556 ∨ b = 4557 ∨ b = 4558 ∨ b = 4559 ∨ b = 4560 ∨ b = 4561 ∨ b = 4562 ∨ b = 4563 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4550
  · exact block_4551
  · exact block_4552
  · exact block_4553
  · exact block_4554
  · exact block_4555
  · exact block_4556
  · exact block_4557
  · exact block_4558
  · exact block_4559
  · exact block_4560
  · exact block_4561
  · exact block_4562
  · exact block_4563

end BFAsymptotic.ExactNode.CachedNode22
