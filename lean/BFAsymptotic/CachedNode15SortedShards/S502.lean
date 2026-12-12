import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3514 : block 3514 = true := by decide +kernel
private theorem block_3515 : block 3515 = true := by decide +kernel
private theorem block_3516 : block 3516 = true := by decide +kernel
private theorem block_3517 : block 3517 = true := by decide +kernel
private theorem block_3518 : block 3518 = true := by decide +kernel
private theorem block_3519 : block 3519 = true := by decide +kernel
private theorem block_3520 : block 3520 = true := by decide +kernel

theorem checked_S502 (b : ℕ) (hl : 3514 ≤ b) (hh : b < 3521) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3514 ∨ b = 3515 ∨ b = 3516 ∨ b = 3517 ∨ b = 3518 ∨ b = 3519 ∨ b = 3520 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3514
  · exact block_3515
  · exact block_3516
  · exact block_3517
  · exact block_3518
  · exact block_3519
  · exact block_3520

end BFAsymptotic.ExactNode.CachedNode15Sorted
