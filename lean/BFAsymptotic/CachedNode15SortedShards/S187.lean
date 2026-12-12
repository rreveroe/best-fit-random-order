import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1309 : block 1309 = true := by decide +kernel
private theorem block_1310 : block 1310 = true := by decide +kernel
private theorem block_1311 : block 1311 = true := by decide +kernel
private theorem block_1312 : block 1312 = true := by decide +kernel
private theorem block_1313 : block 1313 = true := by decide +kernel
private theorem block_1314 : block 1314 = true := by decide +kernel
private theorem block_1315 : block 1315 = true := by decide +kernel

theorem checked_S187 (b : ℕ) (hl : 1309 ≤ b) (hh : b < 1316) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1309 ∨ b = 1310 ∨ b = 1311 ∨ b = 1312 ∨ b = 1313 ∨ b = 1314 ∨ b = 1315 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1309
  · exact block_1310
  · exact block_1311
  · exact block_1312
  · exact block_1313
  · exact block_1314
  · exact block_1315

end BFAsymptotic.ExactNode.CachedNode15Sorted
