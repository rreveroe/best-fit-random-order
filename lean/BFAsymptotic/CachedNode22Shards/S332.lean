import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4648 : block 4648 = true := by decide +kernel
private theorem block_4649 : block 4649 = true := by decide +kernel
private theorem block_4650 : block 4650 = true := by decide +kernel
private theorem block_4651 : block 4651 = true := by decide +kernel
private theorem block_4652 : block 4652 = true := by decide +kernel
private theorem block_4653 : block 4653 = true := by decide +kernel
private theorem block_4654 : block 4654 = true := by decide +kernel
private theorem block_4655 : block 4655 = true := by decide +kernel
private theorem block_4656 : block 4656 = true := by decide +kernel
private theorem block_4657 : block 4657 = true := by decide +kernel
private theorem block_4658 : block 4658 = true := by decide +kernel
private theorem block_4659 : block 4659 = true := by decide +kernel
private theorem block_4660 : block 4660 = true := by decide +kernel
private theorem block_4661 : block 4661 = true := by decide +kernel

theorem checked_S332 (b : ℕ) (hl : 4648 ≤ b) (hh : b < 4662) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4648 ∨ b = 4649 ∨ b = 4650 ∨ b = 4651 ∨ b = 4652 ∨ b = 4653 ∨ b = 4654 ∨ b = 4655 ∨ b = 4656 ∨ b = 4657 ∨ b = 4658 ∨ b = 4659 ∨ b = 4660 ∨ b = 4661 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4648
  · exact block_4649
  · exact block_4650
  · exact block_4651
  · exact block_4652
  · exact block_4653
  · exact block_4654
  · exact block_4655
  · exact block_4656
  · exact block_4657
  · exact block_4658
  · exact block_4659
  · exact block_4660
  · exact block_4661

end BFAsymptotic.ExactNode.CachedNode22
