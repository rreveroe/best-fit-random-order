import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4564 : block 4564 = true := by decide +kernel
private theorem block_4565 : block 4565 = true := by decide +kernel
private theorem block_4566 : block 4566 = true := by decide +kernel
private theorem block_4567 : block 4567 = true := by decide +kernel
private theorem block_4568 : block 4568 = true := by decide +kernel
private theorem block_4569 : block 4569 = true := by decide +kernel
private theorem block_4570 : block 4570 = true := by decide +kernel
private theorem block_4571 : block 4571 = true := by decide +kernel
private theorem block_4572 : block 4572 = true := by decide +kernel
private theorem block_4573 : block 4573 = true := by decide +kernel
private theorem block_4574 : block 4574 = true := by decide +kernel
private theorem block_4575 : block 4575 = true := by decide +kernel
private theorem block_4576 : block 4576 = true := by decide +kernel
private theorem block_4577 : block 4577 = true := by decide +kernel

theorem checked_S326 (b : ℕ) (hl : 4564 ≤ b) (hh : b < 4578) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4564 ∨ b = 4565 ∨ b = 4566 ∨ b = 4567 ∨ b = 4568 ∨ b = 4569 ∨ b = 4570 ∨ b = 4571 ∨ b = 4572 ∨ b = 4573 ∨ b = 4574 ∨ b = 4575 ∨ b = 4576 ∨ b = 4577 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4564
  · exact block_4565
  · exact block_4566
  · exact block_4567
  · exact block_4568
  · exact block_4569
  · exact block_4570
  · exact block_4571
  · exact block_4572
  · exact block_4573
  · exact block_4574
  · exact block_4575
  · exact block_4576
  · exact block_4577

end BFAsymptotic.ExactNode.CachedNode22
