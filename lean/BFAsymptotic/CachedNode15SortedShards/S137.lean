import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_959 : block 959 = true := by decide +kernel
private theorem block_960 : block 960 = true := by decide +kernel
private theorem block_961 : block 961 = true := by decide +kernel
private theorem block_962 : block 962 = true := by decide +kernel
private theorem block_963 : block 963 = true := by decide +kernel
private theorem block_964 : block 964 = true := by decide +kernel
private theorem block_965 : block 965 = true := by decide +kernel

theorem checked_S137 (b : ℕ) (hl : 959 ≤ b) (hh : b < 966) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 959 ∨ b = 960 ∨ b = 961 ∨ b = 962 ∨ b = 963 ∨ b = 964 ∨ b = 965 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_959
  · exact block_960
  · exact block_961
  · exact block_962
  · exact block_963
  · exact block_964
  · exact block_965

end BFAsymptotic.ExactNode.CachedNode15Sorted
