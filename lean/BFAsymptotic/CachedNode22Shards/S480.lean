import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6720 : block 6720 = true := by decide +kernel
private theorem block_6721 : block 6721 = true := by decide +kernel
private theorem block_6722 : block 6722 = true := by decide +kernel
private theorem block_6723 : block 6723 = true := by decide +kernel
private theorem block_6724 : block 6724 = true := by decide +kernel
private theorem block_6725 : block 6725 = true := by decide +kernel
private theorem block_6726 : block 6726 = true := by decide +kernel
private theorem block_6727 : block 6727 = true := by decide +kernel
private theorem block_6728 : block 6728 = true := by decide +kernel
private theorem block_6729 : block 6729 = true := by decide +kernel
private theorem block_6730 : block 6730 = true := by decide +kernel
private theorem block_6731 : block 6731 = true := by decide +kernel
private theorem block_6732 : block 6732 = true := by decide +kernel
private theorem block_6733 : block 6733 = true := by decide +kernel

theorem checked_S480 (b : ℕ) (hl : 6720 ≤ b) (hh : b < 6734) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6720 ∨ b = 6721 ∨ b = 6722 ∨ b = 6723 ∨ b = 6724 ∨ b = 6725 ∨ b = 6726 ∨ b = 6727 ∨ b = 6728 ∨ b = 6729 ∨ b = 6730 ∨ b = 6731 ∨ b = 6732 ∨ b = 6733 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6720
  · exact block_6721
  · exact block_6722
  · exact block_6723
  · exact block_6724
  · exact block_6725
  · exact block_6726
  · exact block_6727
  · exact block_6728
  · exact block_6729
  · exact block_6730
  · exact block_6731
  · exact block_6732
  · exact block_6733

end BFAsymptotic.ExactNode.CachedNode22
