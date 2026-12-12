import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6566 : block 6566 = true := by decide +kernel
private theorem block_6567 : block 6567 = true := by decide +kernel
private theorem block_6568 : block 6568 = true := by decide +kernel
private theorem block_6569 : block 6569 = true := by decide +kernel
private theorem block_6570 : block 6570 = true := by decide +kernel
private theorem block_6571 : block 6571 = true := by decide +kernel
private theorem block_6572 : block 6572 = true := by decide +kernel
private theorem block_6573 : block 6573 = true := by decide +kernel
private theorem block_6574 : block 6574 = true := by decide +kernel
private theorem block_6575 : block 6575 = true := by decide +kernel
private theorem block_6576 : block 6576 = true := by decide +kernel
private theorem block_6577 : block 6577 = true := by decide +kernel
private theorem block_6578 : block 6578 = true := by decide +kernel
private theorem block_6579 : block 6579 = true := by decide +kernel

theorem checked_S469 (b : ℕ) (hl : 6566 ≤ b) (hh : b < 6580) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6566 ∨ b = 6567 ∨ b = 6568 ∨ b = 6569 ∨ b = 6570 ∨ b = 6571 ∨ b = 6572 ∨ b = 6573 ∨ b = 6574 ∨ b = 6575 ∨ b = 6576 ∨ b = 6577 ∨ b = 6578 ∨ b = 6579 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6566
  · exact block_6567
  · exact block_6568
  · exact block_6569
  · exact block_6570
  · exact block_6571
  · exact block_6572
  · exact block_6573
  · exact block_6574
  · exact block_6575
  · exact block_6576
  · exact block_6577
  · exact block_6578
  · exact block_6579

end BFAsymptotic.ExactNode.CachedNode22
