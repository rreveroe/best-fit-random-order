import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2772 : block 2772 = true := by decide +kernel
private theorem block_2773 : block 2773 = true := by decide +kernel
private theorem block_2774 : block 2774 = true := by decide +kernel
private theorem block_2775 : block 2775 = true := by decide +kernel
private theorem block_2776 : block 2776 = true := by decide +kernel
private theorem block_2777 : block 2777 = true := by decide +kernel
private theorem block_2778 : block 2778 = true := by decide +kernel

theorem checked_S396 (b : ℕ) (hl : 2772 ≤ b) (hh : b < 2779) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2772 ∨ b = 2773 ∨ b = 2774 ∨ b = 2775 ∨ b = 2776 ∨ b = 2777 ∨ b = 2778 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2772
  · exact block_2773
  · exact block_2774
  · exact block_2775
  · exact block_2776
  · exact block_2777
  · exact block_2778

end BFAsymptotic.ExactNode.CachedNode15Sorted
