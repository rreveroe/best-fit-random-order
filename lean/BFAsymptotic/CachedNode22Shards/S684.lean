import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9576 : block 9576 = true := by decide +kernel
private theorem block_9577 : block 9577 = true := by decide +kernel
private theorem block_9578 : block 9578 = true := by decide +kernel
private theorem block_9579 : block 9579 = true := by decide +kernel
private theorem block_9580 : block 9580 = true := by decide +kernel
private theorem block_9581 : block 9581 = true := by decide +kernel
private theorem block_9582 : block 9582 = true := by decide +kernel
private theorem block_9583 : block 9583 = true := by decide +kernel
private theorem block_9584 : block 9584 = true := by decide +kernel
private theorem block_9585 : block 9585 = true := by decide +kernel
private theorem block_9586 : block 9586 = true := by decide +kernel
private theorem block_9587 : block 9587 = true := by decide +kernel
private theorem block_9588 : block 9588 = true := by decide +kernel
private theorem block_9589 : block 9589 = true := by decide +kernel

theorem checked_S684 (b : ℕ) (hl : 9576 ≤ b) (hh : b < 9590) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9576 ∨ b = 9577 ∨ b = 9578 ∨ b = 9579 ∨ b = 9580 ∨ b = 9581 ∨ b = 9582 ∨ b = 9583 ∨ b = 9584 ∨ b = 9585 ∨ b = 9586 ∨ b = 9587 ∨ b = 9588 ∨ b = 9589 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9576
  · exact block_9577
  · exact block_9578
  · exact block_9579
  · exact block_9580
  · exact block_9581
  · exact block_9582
  · exact block_9583
  · exact block_9584
  · exact block_9585
  · exact block_9586
  · exact block_9587
  · exact block_9588
  · exact block_9589

end BFAsymptotic.ExactNode.CachedNode22
