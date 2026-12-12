import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2940 : block 2940 = true := by decide +kernel
private theorem block_2941 : block 2941 = true := by decide +kernel
private theorem block_2942 : block 2942 = true := by decide +kernel
private theorem block_2943 : block 2943 = true := by decide +kernel
private theorem block_2944 : block 2944 = true := by decide +kernel
private theorem block_2945 : block 2945 = true := by decide +kernel
private theorem block_2946 : block 2946 = true := by decide +kernel

theorem checked_S420 (b : ℕ) (hl : 2940 ≤ b) (hh : b < 2947) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2940 ∨ b = 2941 ∨ b = 2942 ∨ b = 2943 ∨ b = 2944 ∨ b = 2945 ∨ b = 2946 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2940
  · exact block_2941
  · exact block_2942
  · exact block_2943
  · exact block_2944
  · exact block_2945
  · exact block_2946

end BFAsymptotic.ExactNode.CachedNode15Sorted
