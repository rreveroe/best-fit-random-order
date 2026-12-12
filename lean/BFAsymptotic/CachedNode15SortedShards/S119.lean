import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_833 : block 833 = true := by decide +kernel
private theorem block_834 : block 834 = true := by decide +kernel
private theorem block_835 : block 835 = true := by decide +kernel
private theorem block_836 : block 836 = true := by decide +kernel
private theorem block_837 : block 837 = true := by decide +kernel
private theorem block_838 : block 838 = true := by decide +kernel
private theorem block_839 : block 839 = true := by decide +kernel

theorem checked_S119 (b : ℕ) (hl : 833 ≤ b) (hh : b < 840) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 833 ∨ b = 834 ∨ b = 835 ∨ b = 836 ∨ b = 837 ∨ b = 838 ∨ b = 839 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_833
  · exact block_834
  · exact block_835
  · exact block_836
  · exact block_837
  · exact block_838
  · exact block_839

end BFAsymptotic.ExactNode.CachedNode15Sorted
