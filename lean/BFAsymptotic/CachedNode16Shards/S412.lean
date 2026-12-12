import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3708 : block 3708 = true := by decide +kernel
private theorem block_3709 : block 3709 = true := by decide +kernel
private theorem block_3710 : block 3710 = true := by decide +kernel
private theorem block_3711 : block 3711 = true := by decide +kernel
private theorem block_3712 : block 3712 = true := by decide +kernel
private theorem block_3713 : block 3713 = true := by decide +kernel
private theorem block_3714 : block 3714 = true := by decide +kernel
private theorem block_3715 : block 3715 = true := by decide +kernel
private theorem block_3716 : block 3716 = true := by decide +kernel

theorem checked_S412 (b : ℕ) (hl : 3708 ≤ b) (hh : b < 3717) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3708 ∨ b = 3709 ∨ b = 3710 ∨ b = 3711 ∨ b = 3712 ∨ b = 3713 ∨ b = 3714 ∨ b = 3715 ∨ b = 3716 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3708
  · exact block_3709
  · exact block_3710
  · exact block_3711
  · exact block_3712
  · exact block_3713
  · exact block_3714
  · exact block_3715
  · exact block_3716

end BFAsymptotic.ExactNode.CachedNode16
