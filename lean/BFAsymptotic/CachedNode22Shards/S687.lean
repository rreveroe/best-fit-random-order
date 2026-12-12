import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9618 : block 9618 = true := by decide +kernel
private theorem block_9619 : block 9619 = true := by decide +kernel
private theorem block_9620 : block 9620 = true := by decide +kernel
private theorem block_9621 : block 9621 = true := by decide +kernel
private theorem block_9622 : block 9622 = true := by decide +kernel
private theorem block_9623 : block 9623 = true := by decide +kernel
private theorem block_9624 : block 9624 = true := by decide +kernel
private theorem block_9625 : block 9625 = true := by decide +kernel
private theorem block_9626 : block 9626 = true := by decide +kernel
private theorem block_9627 : block 9627 = true := by decide +kernel
private theorem block_9628 : block 9628 = true := by decide +kernel
private theorem block_9629 : block 9629 = true := by decide +kernel
private theorem block_9630 : block 9630 = true := by decide +kernel
private theorem block_9631 : block 9631 = true := by decide +kernel

theorem checked_S687 (b : ℕ) (hl : 9618 ≤ b) (hh : b < 9632) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9618 ∨ b = 9619 ∨ b = 9620 ∨ b = 9621 ∨ b = 9622 ∨ b = 9623 ∨ b = 9624 ∨ b = 9625 ∨ b = 9626 ∨ b = 9627 ∨ b = 9628 ∨ b = 9629 ∨ b = 9630 ∨ b = 9631 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9618
  · exact block_9619
  · exact block_9620
  · exact block_9621
  · exact block_9622
  · exact block_9623
  · exact block_9624
  · exact block_9625
  · exact block_9626
  · exact block_9627
  · exact block_9628
  · exact block_9629
  · exact block_9630
  · exact block_9631

end BFAsymptotic.ExactNode.CachedNode22
