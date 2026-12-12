import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_819 : block 819 = true := by decide +kernel
private theorem block_820 : block 820 = true := by decide +kernel
private theorem block_821 : block 821 = true := by decide +kernel
private theorem block_822 : block 822 = true := by decide +kernel
private theorem block_823 : block 823 = true := by decide +kernel
private theorem block_824 : block 824 = true := by decide +kernel
private theorem block_825 : block 825 = true := by decide +kernel

theorem checked_S117 (b : ℕ) (hl : 819 ≤ b) (hh : b < 826) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 819 ∨ b = 820 ∨ b = 821 ∨ b = 822 ∨ b = 823 ∨ b = 824 ∨ b = 825 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_819
  · exact block_820
  · exact block_821
  · exact block_822
  · exact block_823
  · exact block_824
  · exact block_825

end BFAsymptotic.ExactNode.CachedNode15Sorted
