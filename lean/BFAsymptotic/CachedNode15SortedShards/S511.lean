import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3577 : block 3577 = true := by decide +kernel
private theorem block_3578 : block 3578 = true := by decide +kernel
private theorem block_3579 : block 3579 = true := by decide +kernel
private theorem block_3580 : block 3580 = true := by decide +kernel
private theorem block_3581 : block 3581 = true := by decide +kernel
private theorem block_3582 : block 3582 = true := by decide +kernel
private theorem block_3583 : block 3583 = true := by decide +kernel

theorem checked_S511 (b : ℕ) (hl : 3577 ≤ b) (hh : b < 3584) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3577 ∨ b = 3578 ∨ b = 3579 ∨ b = 3580 ∨ b = 3581 ∨ b = 3582 ∨ b = 3583 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3577
  · exact block_3578
  · exact block_3579
  · exact block_3580
  · exact block_3581
  · exact block_3582
  · exact block_3583

end BFAsymptotic.ExactNode.CachedNode15Sorted
