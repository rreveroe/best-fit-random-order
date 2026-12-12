import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3500 : block 3500 = true := by decide +kernel
private theorem block_3501 : block 3501 = true := by decide +kernel
private theorem block_3502 : block 3502 = true := by decide +kernel
private theorem block_3503 : block 3503 = true := by decide +kernel
private theorem block_3504 : block 3504 = true := by decide +kernel
private theorem block_3505 : block 3505 = true := by decide +kernel
private theorem block_3506 : block 3506 = true := by decide +kernel

theorem checked_S500 (b : ℕ) (hl : 3500 ≤ b) (hh : b < 3507) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3500 ∨ b = 3501 ∨ b = 3502 ∨ b = 3503 ∨ b = 3504 ∨ b = 3505 ∨ b = 3506 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3500
  · exact block_3501
  · exact block_3502
  · exact block_3503
  · exact block_3504
  · exact block_3505
  · exact block_3506

end BFAsymptotic.ExactNode.CachedNode15Sorted
