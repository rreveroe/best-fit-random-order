import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1267 : block 1267 = true := by decide +kernel
private theorem block_1268 : block 1268 = true := by decide +kernel
private theorem block_1269 : block 1269 = true := by decide +kernel
private theorem block_1270 : block 1270 = true := by decide +kernel
private theorem block_1271 : block 1271 = true := by decide +kernel
private theorem block_1272 : block 1272 = true := by decide +kernel
private theorem block_1273 : block 1273 = true := by decide +kernel

theorem checked_S181 (b : ℕ) (hl : 1267 ≤ b) (hh : b < 1274) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1267 ∨ b = 1268 ∨ b = 1269 ∨ b = 1270 ∨ b = 1271 ∨ b = 1272 ∨ b = 1273 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1267
  · exact block_1268
  · exact block_1269
  · exact block_1270
  · exact block_1271
  · exact block_1272
  · exact block_1273

end BFAsymptotic.ExactNode.CachedNode15Sorted
