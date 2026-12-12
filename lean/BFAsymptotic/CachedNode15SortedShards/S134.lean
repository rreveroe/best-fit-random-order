import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_938 : block 938 = true := by decide +kernel
private theorem block_939 : block 939 = true := by decide +kernel
private theorem block_940 : block 940 = true := by decide +kernel
private theorem block_941 : block 941 = true := by decide +kernel
private theorem block_942 : block 942 = true := by decide +kernel
private theorem block_943 : block 943 = true := by decide +kernel
private theorem block_944 : block 944 = true := by decide +kernel

theorem checked_S134 (b : ℕ) (hl : 938 ≤ b) (hh : b < 945) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 938 ∨ b = 939 ∨ b = 940 ∨ b = 941 ∨ b = 942 ∨ b = 943 ∨ b = 944 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_938
  · exact block_939
  · exact block_940
  · exact block_941
  · exact block_942
  · exact block_943
  · exact block_944

end BFAsymptotic.ExactNode.CachedNode15Sorted
