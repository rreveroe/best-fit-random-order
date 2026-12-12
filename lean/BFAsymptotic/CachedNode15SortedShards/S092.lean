import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_644 : block 644 = true := by decide +kernel
private theorem block_645 : block 645 = true := by decide +kernel
private theorem block_646 : block 646 = true := by decide +kernel
private theorem block_647 : block 647 = true := by decide +kernel
private theorem block_648 : block 648 = true := by decide +kernel
private theorem block_649 : block 649 = true := by decide +kernel
private theorem block_650 : block 650 = true := by decide +kernel

theorem checked_S092 (b : ℕ) (hl : 644 ≤ b) (hh : b < 651) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 644 ∨ b = 645 ∨ b = 646 ∨ b = 647 ∨ b = 648 ∨ b = 649 ∨ b = 650 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_644
  · exact block_645
  · exact block_646
  · exact block_647
  · exact block_648
  · exact block_649
  · exact block_650

end BFAsymptotic.ExactNode.CachedNode15Sorted
