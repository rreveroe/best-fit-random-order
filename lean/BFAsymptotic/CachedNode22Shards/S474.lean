import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6636 : block 6636 = true := by decide +kernel
private theorem block_6637 : block 6637 = true := by decide +kernel
private theorem block_6638 : block 6638 = true := by decide +kernel
private theorem block_6639 : block 6639 = true := by decide +kernel
private theorem block_6640 : block 6640 = true := by decide +kernel
private theorem block_6641 : block 6641 = true := by decide +kernel
private theorem block_6642 : block 6642 = true := by decide +kernel
private theorem block_6643 : block 6643 = true := by decide +kernel
private theorem block_6644 : block 6644 = true := by decide +kernel
private theorem block_6645 : block 6645 = true := by decide +kernel
private theorem block_6646 : block 6646 = true := by decide +kernel
private theorem block_6647 : block 6647 = true := by decide +kernel
private theorem block_6648 : block 6648 = true := by decide +kernel
private theorem block_6649 : block 6649 = true := by decide +kernel

theorem checked_S474 (b : ℕ) (hl : 6636 ≤ b) (hh : b < 6650) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6636 ∨ b = 6637 ∨ b = 6638 ∨ b = 6639 ∨ b = 6640 ∨ b = 6641 ∨ b = 6642 ∨ b = 6643 ∨ b = 6644 ∨ b = 6645 ∨ b = 6646 ∨ b = 6647 ∨ b = 6648 ∨ b = 6649 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6636
  · exact block_6637
  · exact block_6638
  · exact block_6639
  · exact block_6640
  · exact block_6641
  · exact block_6642
  · exact block_6643
  · exact block_6644
  · exact block_6645
  · exact block_6646
  · exact block_6647
  · exact block_6648
  · exact block_6649

end BFAsymptotic.ExactNode.CachedNode22
