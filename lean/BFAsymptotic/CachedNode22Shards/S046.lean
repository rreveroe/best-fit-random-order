import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_644 : block 644 = true := by decide +kernel
private theorem block_645 : block 645 = true := by decide +kernel
private theorem block_646 : block 646 = true := by decide +kernel
private theorem block_647 : block 647 = true := by decide +kernel
private theorem block_648 : block 648 = true := by decide +kernel
private theorem block_649 : block 649 = true := by decide +kernel
private theorem block_650 : block 650 = true := by decide +kernel
private theorem block_651 : block 651 = true := by decide +kernel
private theorem block_652 : block 652 = true := by decide +kernel
private theorem block_653 : block 653 = true := by decide +kernel
private theorem block_654 : block 654 = true := by decide +kernel
private theorem block_655 : block 655 = true := by decide +kernel
private theorem block_656 : block 656 = true := by decide +kernel
private theorem block_657 : block 657 = true := by decide +kernel

theorem checked_S046 (b : ℕ) (hl : 644 ≤ b) (hh : b < 658) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 644 ∨ b = 645 ∨ b = 646 ∨ b = 647 ∨ b = 648 ∨ b = 649 ∨ b = 650 ∨ b = 651 ∨ b = 652 ∨ b = 653 ∨ b = 654 ∨ b = 655 ∨ b = 656 ∨ b = 657 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_644
  · exact block_645
  · exact block_646
  · exact block_647
  · exact block_648
  · exact block_649
  · exact block_650
  · exact block_651
  · exact block_652
  · exact block_653
  · exact block_654
  · exact block_655
  · exact block_656
  · exact block_657

end BFAsymptotic.ExactNode.CachedNode22
