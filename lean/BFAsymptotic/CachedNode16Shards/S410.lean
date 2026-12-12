import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3690 : block 3690 = true := by decide +kernel
private theorem block_3691 : block 3691 = true := by decide +kernel
private theorem block_3692 : block 3692 = true := by decide +kernel
private theorem block_3693 : block 3693 = true := by decide +kernel
private theorem block_3694 : block 3694 = true := by decide +kernel
private theorem block_3695 : block 3695 = true := by decide +kernel
private theorem block_3696 : block 3696 = true := by decide +kernel
private theorem block_3697 : block 3697 = true := by decide +kernel
private theorem block_3698 : block 3698 = true := by decide +kernel

theorem checked_S410 (b : ℕ) (hl : 3690 ≤ b) (hh : b < 3699) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3690 ∨ b = 3691 ∨ b = 3692 ∨ b = 3693 ∨ b = 3694 ∨ b = 3695 ∨ b = 3696 ∨ b = 3697 ∨ b = 3698 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3690
  · exact block_3691
  · exact block_3692
  · exact block_3693
  · exact block_3694
  · exact block_3695
  · exact block_3696
  · exact block_3697
  · exact block_3698

end BFAsymptotic.ExactNode.CachedNode16
