import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3600 : block 3600 = true := by decide +kernel
private theorem block_3601 : block 3601 = true := by decide +kernel
private theorem block_3602 : block 3602 = true := by decide +kernel
private theorem block_3603 : block 3603 = true := by decide +kernel
private theorem block_3604 : block 3604 = true := by decide +kernel
private theorem block_3605 : block 3605 = true := by decide +kernel
private theorem block_3606 : block 3606 = true := by decide +kernel
private theorem block_3607 : block 3607 = true := by decide +kernel
private theorem block_3608 : block 3608 = true := by decide +kernel

theorem checked_S400 (b : ℕ) (hl : 3600 ≤ b) (hh : b < 3609) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3600 ∨ b = 3601 ∨ b = 3602 ∨ b = 3603 ∨ b = 3604 ∨ b = 3605 ∨ b = 3606 ∨ b = 3607 ∨ b = 3608 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3600
  · exact block_3601
  · exact block_3602
  · exact block_3603
  · exact block_3604
  · exact block_3605
  · exact block_3606
  · exact block_3607
  · exact block_3608

end BFAsymptotic.ExactNode.CachedNode16
