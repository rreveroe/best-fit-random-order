import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6538 : block 6538 = true := by decide +kernel
private theorem block_6539 : block 6539 = true := by decide +kernel
private theorem block_6540 : block 6540 = true := by decide +kernel
private theorem block_6541 : block 6541 = true := by decide +kernel
private theorem block_6542 : block 6542 = true := by decide +kernel
private theorem block_6543 : block 6543 = true := by decide +kernel
private theorem block_6544 : block 6544 = true := by decide +kernel
private theorem block_6545 : block 6545 = true := by decide +kernel
private theorem block_6546 : block 6546 = true := by decide +kernel
private theorem block_6547 : block 6547 = true := by decide +kernel
private theorem block_6548 : block 6548 = true := by decide +kernel
private theorem block_6549 : block 6549 = true := by decide +kernel
private theorem block_6550 : block 6550 = true := by decide +kernel
private theorem block_6551 : block 6551 = true := by decide +kernel

theorem checked_S467 (b : ℕ) (hl : 6538 ≤ b) (hh : b < 6552) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6538 ∨ b = 6539 ∨ b = 6540 ∨ b = 6541 ∨ b = 6542 ∨ b = 6543 ∨ b = 6544 ∨ b = 6545 ∨ b = 6546 ∨ b = 6547 ∨ b = 6548 ∨ b = 6549 ∨ b = 6550 ∨ b = 6551 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6538
  · exact block_6539
  · exact block_6540
  · exact block_6541
  · exact block_6542
  · exact block_6543
  · exact block_6544
  · exact block_6545
  · exact block_6546
  · exact block_6547
  · exact block_6548
  · exact block_6549
  · exact block_6550
  · exact block_6551

end BFAsymptotic.ExactNode.CachedNode22
