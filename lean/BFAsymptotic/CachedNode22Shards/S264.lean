import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3696 : block 3696 = true := by decide +kernel
private theorem block_3697 : block 3697 = true := by decide +kernel
private theorem block_3698 : block 3698 = true := by decide +kernel
private theorem block_3699 : block 3699 = true := by decide +kernel
private theorem block_3700 : block 3700 = true := by decide +kernel
private theorem block_3701 : block 3701 = true := by decide +kernel
private theorem block_3702 : block 3702 = true := by decide +kernel
private theorem block_3703 : block 3703 = true := by decide +kernel
private theorem block_3704 : block 3704 = true := by decide +kernel
private theorem block_3705 : block 3705 = true := by decide +kernel
private theorem block_3706 : block 3706 = true := by decide +kernel
private theorem block_3707 : block 3707 = true := by decide +kernel
private theorem block_3708 : block 3708 = true := by decide +kernel
private theorem block_3709 : block 3709 = true := by decide +kernel

theorem checked_S264 (b : ℕ) (hl : 3696 ≤ b) (hh : b < 3710) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3696 ∨ b = 3697 ∨ b = 3698 ∨ b = 3699 ∨ b = 3700 ∨ b = 3701 ∨ b = 3702 ∨ b = 3703 ∨ b = 3704 ∨ b = 3705 ∨ b = 3706 ∨ b = 3707 ∨ b = 3708 ∨ b = 3709 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3696
  · exact block_3697
  · exact block_3698
  · exact block_3699
  · exact block_3700
  · exact block_3701
  · exact block_3702
  · exact block_3703
  · exact block_3704
  · exact block_3705
  · exact block_3706
  · exact block_3707
  · exact block_3708
  · exact block_3709

end BFAsymptotic.ExactNode.CachedNode22
