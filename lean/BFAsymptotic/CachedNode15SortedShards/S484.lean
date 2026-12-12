import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3388 : block 3388 = true := by decide +kernel
private theorem block_3389 : block 3389 = true := by decide +kernel
private theorem block_3390 : block 3390 = true := by decide +kernel
private theorem block_3391 : block 3391 = true := by decide +kernel
private theorem block_3392 : block 3392 = true := by decide +kernel
private theorem block_3393 : block 3393 = true := by decide +kernel
private theorem block_3394 : block 3394 = true := by decide +kernel

theorem checked_S484 (b : ℕ) (hl : 3388 ≤ b) (hh : b < 3395) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3388 ∨ b = 3389 ∨ b = 3390 ∨ b = 3391 ∨ b = 3392 ∨ b = 3393 ∨ b = 3394 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3388
  · exact block_3389
  · exact block_3390
  · exact block_3391
  · exact block_3392
  · exact block_3393
  · exact block_3394

end BFAsymptotic.ExactNode.CachedNode15Sorted
