import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3626 : block 3626 = true := by decide +kernel
private theorem block_3627 : block 3627 = true := by decide +kernel
private theorem block_3628 : block 3628 = true := by decide +kernel
private theorem block_3629 : block 3629 = true := by decide +kernel
private theorem block_3630 : block 3630 = true := by decide +kernel
private theorem block_3631 : block 3631 = true := by decide +kernel
private theorem block_3632 : block 3632 = true := by decide +kernel
private theorem block_3633 : block 3633 = true := by decide +kernel
private theorem block_3634 : block 3634 = true := by decide +kernel
private theorem block_3635 : block 3635 = true := by decide +kernel
private theorem block_3636 : block 3636 = true := by decide +kernel
private theorem block_3637 : block 3637 = true := by decide +kernel
private theorem block_3638 : block 3638 = true := by decide +kernel
private theorem block_3639 : block 3639 = true := by decide +kernel

theorem checked_S259 (b : ℕ) (hl : 3626 ≤ b) (hh : b < 3640) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3626 ∨ b = 3627 ∨ b = 3628 ∨ b = 3629 ∨ b = 3630 ∨ b = 3631 ∨ b = 3632 ∨ b = 3633 ∨ b = 3634 ∨ b = 3635 ∨ b = 3636 ∨ b = 3637 ∨ b = 3638 ∨ b = 3639 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3626
  · exact block_3627
  · exact block_3628
  · exact block_3629
  · exact block_3630
  · exact block_3631
  · exact block_3632
  · exact block_3633
  · exact block_3634
  · exact block_3635
  · exact block_3636
  · exact block_3637
  · exact block_3638
  · exact block_3639

end BFAsymptotic.ExactNode.CachedNode22
