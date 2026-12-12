import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3353 : block 3353 = true := by decide +kernel
private theorem block_3354 : block 3354 = true := by decide +kernel
private theorem block_3355 : block 3355 = true := by decide +kernel
private theorem block_3356 : block 3356 = true := by decide +kernel
private theorem block_3357 : block 3357 = true := by decide +kernel
private theorem block_3358 : block 3358 = true := by decide +kernel
private theorem block_3359 : block 3359 = true := by decide +kernel

theorem checked_S479 (b : ℕ) (hl : 3353 ≤ b) (hh : b < 3360) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3353 ∨ b = 3354 ∨ b = 3355 ∨ b = 3356 ∨ b = 3357 ∨ b = 3358 ∨ b = 3359 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3353
  · exact block_3354
  · exact block_3355
  · exact block_3356
  · exact block_3357
  · exact block_3358
  · exact block_3359

end BFAsymptotic.ExactNode.CachedNode15Sorted
