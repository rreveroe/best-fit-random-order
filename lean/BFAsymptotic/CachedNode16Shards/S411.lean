import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3699 : block 3699 = true := by decide +kernel
private theorem block_3700 : block 3700 = true := by decide +kernel
private theorem block_3701 : block 3701 = true := by decide +kernel
private theorem block_3702 : block 3702 = true := by decide +kernel
private theorem block_3703 : block 3703 = true := by decide +kernel
private theorem block_3704 : block 3704 = true := by decide +kernel
private theorem block_3705 : block 3705 = true := by decide +kernel
private theorem block_3706 : block 3706 = true := by decide +kernel
private theorem block_3707 : block 3707 = true := by decide +kernel

theorem checked_S411 (b : ℕ) (hl : 3699 ≤ b) (hh : b < 3708) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3699 ∨ b = 3700 ∨ b = 3701 ∨ b = 3702 ∨ b = 3703 ∨ b = 3704 ∨ b = 3705 ∨ b = 3706 ∨ b = 3707 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3699
  · exact block_3700
  · exact block_3701
  · exact block_3702
  · exact block_3703
  · exact block_3704
  · exact block_3705
  · exact block_3706
  · exact block_3707

end BFAsymptotic.ExactNode.CachedNode16
