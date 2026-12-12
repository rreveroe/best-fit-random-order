import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7574 : block 7574 = true := by decide +kernel
private theorem block_7575 : block 7575 = true := by decide +kernel
private theorem block_7576 : block 7576 = true := by decide +kernel
private theorem block_7577 : block 7577 = true := by decide +kernel
private theorem block_7578 : block 7578 = true := by decide +kernel
private theorem block_7579 : block 7579 = true := by decide +kernel
private theorem block_7580 : block 7580 = true := by decide +kernel
private theorem block_7581 : block 7581 = true := by decide +kernel
private theorem block_7582 : block 7582 = true := by decide +kernel
private theorem block_7583 : block 7583 = true := by decide +kernel
private theorem block_7584 : block 7584 = true := by decide +kernel
private theorem block_7585 : block 7585 = true := by decide +kernel
private theorem block_7586 : block 7586 = true := by decide +kernel
private theorem block_7587 : block 7587 = true := by decide +kernel

theorem checked_S541 (b : ℕ) (hl : 7574 ≤ b) (hh : b < 7588) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7574 ∨ b = 7575 ∨ b = 7576 ∨ b = 7577 ∨ b = 7578 ∨ b = 7579 ∨ b = 7580 ∨ b = 7581 ∨ b = 7582 ∨ b = 7583 ∨ b = 7584 ∨ b = 7585 ∨ b = 7586 ∨ b = 7587 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7574
  · exact block_7575
  · exact block_7576
  · exact block_7577
  · exact block_7578
  · exact block_7579
  · exact block_7580
  · exact block_7581
  · exact block_7582
  · exact block_7583
  · exact block_7584
  · exact block_7585
  · exact block_7586
  · exact block_7587

end BFAsymptotic.ExactNode.CachedNode22
