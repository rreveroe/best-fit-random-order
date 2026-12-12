import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1316 : block 1316 = true := by decide +kernel
private theorem block_1317 : block 1317 = true := by decide +kernel
private theorem block_1318 : block 1318 = true := by decide +kernel
private theorem block_1319 : block 1319 = true := by decide +kernel
private theorem block_1320 : block 1320 = true := by decide +kernel
private theorem block_1321 : block 1321 = true := by decide +kernel
private theorem block_1322 : block 1322 = true := by decide +kernel

theorem checked_S188 (b : ℕ) (hl : 1316 ≤ b) (hh : b < 1323) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1316 ∨ b = 1317 ∨ b = 1318 ∨ b = 1319 ∨ b = 1320 ∨ b = 1321 ∨ b = 1322 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1316
  · exact block_1317
  · exact block_1318
  · exact block_1319
  · exact block_1320
  · exact block_1321
  · exact block_1322

end BFAsymptotic.ExactNode.CachedNode15Sorted
