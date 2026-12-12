import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10696 : block 10696 = true := by decide +kernel
private theorem block_10697 : block 10697 = true := by decide +kernel
private theorem block_10698 : block 10698 = true := by decide +kernel
private theorem block_10699 : block 10699 = true := by decide +kernel
private theorem block_10700 : block 10700 = true := by decide +kernel
private theorem block_10701 : block 10701 = true := by decide +kernel
private theorem block_10702 : block 10702 = true := by decide +kernel
private theorem block_10703 : block 10703 = true := by decide +kernel
private theorem block_10704 : block 10704 = true := by decide +kernel
private theorem block_10705 : block 10705 = true := by decide +kernel
private theorem block_10706 : block 10706 = true := by decide +kernel
private theorem block_10707 : block 10707 = true := by decide +kernel
private theorem block_10708 : block 10708 = true := by decide +kernel
private theorem block_10709 : block 10709 = true := by decide +kernel

theorem checked_S764 (b : ℕ) (hl : 10696 ≤ b) (hh : b < 10710) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10696 ∨ b = 10697 ∨ b = 10698 ∨ b = 10699 ∨ b = 10700 ∨ b = 10701 ∨ b = 10702 ∨ b = 10703 ∨ b = 10704 ∨ b = 10705 ∨ b = 10706 ∨ b = 10707 ∨ b = 10708 ∨ b = 10709 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10696
  · exact block_10697
  · exact block_10698
  · exact block_10699
  · exact block_10700
  · exact block_10701
  · exact block_10702
  · exact block_10703
  · exact block_10704
  · exact block_10705
  · exact block_10706
  · exact block_10707
  · exact block_10708
  · exact block_10709

end BFAsymptotic.ExactNode.CachedNode22
