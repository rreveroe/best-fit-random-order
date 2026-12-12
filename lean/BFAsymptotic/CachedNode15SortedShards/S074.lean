import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_518 : block 518 = true := by decide +kernel
private theorem block_519 : block 519 = true := by decide +kernel
private theorem block_520 : block 520 = true := by decide +kernel
private theorem block_521 : block 521 = true := by decide +kernel
private theorem block_522 : block 522 = true := by decide +kernel
private theorem block_523 : block 523 = true := by decide +kernel
private theorem block_524 : block 524 = true := by decide +kernel

theorem checked_S074 (b : ℕ) (hl : 518 ≤ b) (hh : b < 525) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 518 ∨ b = 519 ∨ b = 520 ∨ b = 521 ∨ b = 522 ∨ b = 523 ∨ b = 524 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_518
  · exact block_519
  · exact block_520
  · exact block_521
  · exact block_522
  · exact block_523
  · exact block_524

end BFAsymptotic.ExactNode.CachedNode15Sorted
