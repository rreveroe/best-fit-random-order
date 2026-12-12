import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1050 : block 1050 = true := by decide +kernel
private theorem block_1051 : block 1051 = true := by decide +kernel
private theorem block_1052 : block 1052 = true := by decide +kernel
private theorem block_1053 : block 1053 = true := by decide +kernel
private theorem block_1054 : block 1054 = true := by decide +kernel
private theorem block_1055 : block 1055 = true := by decide +kernel
private theorem block_1056 : block 1056 = true := by decide +kernel

theorem checked_S150 (b : ℕ) (hl : 1050 ≤ b) (hh : b < 1057) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1050 ∨ b = 1051 ∨ b = 1052 ∨ b = 1053 ∨ b = 1054 ∨ b = 1055 ∨ b = 1056 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1050
  · exact block_1051
  · exact block_1052
  · exact block_1053
  · exact block_1054
  · exact block_1055
  · exact block_1056

end BFAsymptotic.ExactNode.CachedNode15Sorted
