import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3627 : block 3627 = true := by decide +kernel
private theorem block_3628 : block 3628 = true := by decide +kernel
private theorem block_3629 : block 3629 = true := by decide +kernel
private theorem block_3630 : block 3630 = true := by decide +kernel
private theorem block_3631 : block 3631 = true := by decide +kernel
private theorem block_3632 : block 3632 = true := by decide +kernel
private theorem block_3633 : block 3633 = true := by decide +kernel
private theorem block_3634 : block 3634 = true := by decide +kernel
private theorem block_3635 : block 3635 = true := by decide +kernel

theorem checked_S403 (b : ℕ) (hl : 3627 ≤ b) (hh : b < 3636) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3627 ∨ b = 3628 ∨ b = 3629 ∨ b = 3630 ∨ b = 3631 ∨ b = 3632 ∨ b = 3633 ∨ b = 3634 ∨ b = 3635 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3627
  · exact block_3628
  · exact block_3629
  · exact block_3630
  · exact block_3631
  · exact block_3632
  · exact block_3633
  · exact block_3634
  · exact block_3635

end BFAsymptotic.ExactNode.CachedNode16
