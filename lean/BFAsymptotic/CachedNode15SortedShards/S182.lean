import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1274 : block 1274 = true := by decide +kernel
private theorem block_1275 : block 1275 = true := by decide +kernel
private theorem block_1276 : block 1276 = true := by decide +kernel
private theorem block_1277 : block 1277 = true := by decide +kernel
private theorem block_1278 : block 1278 = true := by decide +kernel
private theorem block_1279 : block 1279 = true := by decide +kernel
private theorem block_1280 : block 1280 = true := by decide +kernel

theorem checked_S182 (b : ℕ) (hl : 1274 ≤ b) (hh : b < 1281) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1274 ∨ b = 1275 ∨ b = 1276 ∨ b = 1277 ∨ b = 1278 ∨ b = 1279 ∨ b = 1280 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1274
  · exact block_1275
  · exact block_1276
  · exact block_1277
  · exact block_1278
  · exact block_1279
  · exact block_1280

end BFAsymptotic.ExactNode.CachedNode15Sorted
