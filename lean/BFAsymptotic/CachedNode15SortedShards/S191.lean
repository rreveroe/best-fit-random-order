import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1337 : block 1337 = true := by decide +kernel
private theorem block_1338 : block 1338 = true := by decide +kernel
private theorem block_1339 : block 1339 = true := by decide +kernel
private theorem block_1340 : block 1340 = true := by decide +kernel
private theorem block_1341 : block 1341 = true := by decide +kernel
private theorem block_1342 : block 1342 = true := by decide +kernel
private theorem block_1343 : block 1343 = true := by decide +kernel

theorem checked_S191 (b : ℕ) (hl : 1337 ≤ b) (hh : b < 1344) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1337 ∨ b = 1338 ∨ b = 1339 ∨ b = 1340 ∨ b = 1341 ∨ b = 1342 ∨ b = 1343 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1337
  · exact block_1338
  · exact block_1339
  · exact block_1340
  · exact block_1341
  · exact block_1342
  · exact block_1343

end BFAsymptotic.ExactNode.CachedNode15Sorted
