import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3682 : block 3682 = true := by decide +kernel
private theorem block_3683 : block 3683 = true := by decide +kernel
private theorem block_3684 : block 3684 = true := by decide +kernel
private theorem block_3685 : block 3685 = true := by decide +kernel
private theorem block_3686 : block 3686 = true := by decide +kernel
private theorem block_3687 : block 3687 = true := by decide +kernel
private theorem block_3688 : block 3688 = true := by decide +kernel
private theorem block_3689 : block 3689 = true := by decide +kernel
private theorem block_3690 : block 3690 = true := by decide +kernel
private theorem block_3691 : block 3691 = true := by decide +kernel
private theorem block_3692 : block 3692 = true := by decide +kernel
private theorem block_3693 : block 3693 = true := by decide +kernel
private theorem block_3694 : block 3694 = true := by decide +kernel
private theorem block_3695 : block 3695 = true := by decide +kernel

theorem checked_S263 (b : ℕ) (hl : 3682 ≤ b) (hh : b < 3696) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3682 ∨ b = 3683 ∨ b = 3684 ∨ b = 3685 ∨ b = 3686 ∨ b = 3687 ∨ b = 3688 ∨ b = 3689 ∨ b = 3690 ∨ b = 3691 ∨ b = 3692 ∨ b = 3693 ∨ b = 3694 ∨ b = 3695 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3682
  · exact block_3683
  · exact block_3684
  · exact block_3685
  · exact block_3686
  · exact block_3687
  · exact block_3688
  · exact block_3689
  · exact block_3690
  · exact block_3691
  · exact block_3692
  · exact block_3693
  · exact block_3694
  · exact block_3695

end BFAsymptotic.ExactNode.CachedNode22
