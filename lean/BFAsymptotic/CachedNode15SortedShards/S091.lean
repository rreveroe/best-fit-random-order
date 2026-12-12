import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_637 : block 637 = true := by decide +kernel
private theorem block_638 : block 638 = true := by decide +kernel
private theorem block_639 : block 639 = true := by decide +kernel
private theorem block_640 : block 640 = true := by decide +kernel
private theorem block_641 : block 641 = true := by decide +kernel
private theorem block_642 : block 642 = true := by decide +kernel
private theorem block_643 : block 643 = true := by decide +kernel

theorem checked_S091 (b : ℕ) (hl : 637 ≤ b) (hh : b < 644) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 637 ∨ b = 638 ∨ b = 639 ∨ b = 640 ∨ b = 641 ∨ b = 642 ∨ b = 643 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_637
  · exact block_638
  · exact block_639
  · exact block_640
  · exact block_641
  · exact block_642
  · exact block_643

end BFAsymptotic.ExactNode.CachedNode15Sorted
