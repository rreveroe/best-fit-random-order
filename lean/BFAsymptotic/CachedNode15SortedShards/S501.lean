import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3507 : block 3507 = true := by decide +kernel
private theorem block_3508 : block 3508 = true := by decide +kernel
private theorem block_3509 : block 3509 = true := by decide +kernel
private theorem block_3510 : block 3510 = true := by decide +kernel
private theorem block_3511 : block 3511 = true := by decide +kernel
private theorem block_3512 : block 3512 = true := by decide +kernel
private theorem block_3513 : block 3513 = true := by decide +kernel

theorem checked_S501 (b : ℕ) (hl : 3507 ≤ b) (hh : b < 3514) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3507 ∨ b = 3508 ∨ b = 3509 ∨ b = 3510 ∨ b = 3511 ∨ b = 3512 ∨ b = 3513 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3507
  · exact block_3508
  · exact block_3509
  · exact block_3510
  · exact block_3511
  · exact block_3512
  · exact block_3513

end BFAsymptotic.ExactNode.CachedNode15Sorted
