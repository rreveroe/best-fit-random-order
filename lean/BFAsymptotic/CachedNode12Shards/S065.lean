import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_650 : block 650 = true := by decide +kernel
private theorem block_651 : block 651 = true := by decide +kernel
private theorem block_652 : block 652 = true := by decide +kernel
private theorem block_653 : block 653 = true := by decide +kernel
private theorem block_654 : block 654 = true := by decide +kernel
private theorem block_655 : block 655 = true := by decide +kernel
private theorem block_656 : block 656 = true := by decide +kernel
private theorem block_657 : block 657 = true := by decide +kernel
private theorem block_658 : block 658 = true := by decide +kernel
private theorem block_659 : block 659 = true := by decide +kernel

theorem checked_S065 (b : ℕ) (hl : 650 ≤ b) (hh : b < 660) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 650 ∨ b = 651 ∨ b = 652 ∨ b = 653 ∨ b = 654 ∨ b = 655 ∨ b = 656 ∨ b = 657 ∨ b = 658 ∨ b = 659 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_650
  · exact block_651
  · exact block_652
  · exact block_653
  · exact block_654
  · exact block_655
  · exact block_656
  · exact block_657
  · exact block_658
  · exact block_659

end BFAsymptotic.ExactNode.CachedNode12
