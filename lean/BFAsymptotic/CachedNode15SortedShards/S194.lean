import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1358 : block 1358 = true := by decide +kernel
private theorem block_1359 : block 1359 = true := by decide +kernel
private theorem block_1360 : block 1360 = true := by decide +kernel
private theorem block_1361 : block 1361 = true := by decide +kernel
private theorem block_1362 : block 1362 = true := by decide +kernel
private theorem block_1363 : block 1363 = true := by decide +kernel
private theorem block_1364 : block 1364 = true := by decide +kernel

theorem checked_S194 (b : ℕ) (hl : 1358 ≤ b) (hh : b < 1365) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1358 ∨ b = 1359 ∨ b = 1360 ∨ b = 1361 ∨ b = 1362 ∨ b = 1363 ∨ b = 1364 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1358
  · exact block_1359
  · exact block_1360
  · exact block_1361
  · exact block_1362
  · exact block_1363
  · exact block_1364

end BFAsymptotic.ExactNode.CachedNode15Sorted
