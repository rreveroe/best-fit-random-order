import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3381 : block 3381 = true := by decide +kernel
private theorem block_3382 : block 3382 = true := by decide +kernel
private theorem block_3383 : block 3383 = true := by decide +kernel
private theorem block_3384 : block 3384 = true := by decide +kernel
private theorem block_3385 : block 3385 = true := by decide +kernel
private theorem block_3386 : block 3386 = true := by decide +kernel
private theorem block_3387 : block 3387 = true := by decide +kernel

theorem checked_S483 (b : ℕ) (hl : 3381 ≤ b) (hh : b < 3388) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3381 ∨ b = 3382 ∨ b = 3383 ∨ b = 3384 ∨ b = 3385 ∨ b = 3386 ∨ b = 3387 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3381
  · exact block_3382
  · exact block_3383
  · exact block_3384
  · exact block_3385
  · exact block_3386
  · exact block_3387

end BFAsymptotic.ExactNode.CachedNode15Sorted
