import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3311 : block 3311 = true := by decide +kernel
private theorem block_3312 : block 3312 = true := by decide +kernel
private theorem block_3313 : block 3313 = true := by decide +kernel
private theorem block_3314 : block 3314 = true := by decide +kernel
private theorem block_3315 : block 3315 = true := by decide +kernel
private theorem block_3316 : block 3316 = true := by decide +kernel
private theorem block_3317 : block 3317 = true := by decide +kernel

theorem checked_S473 (b : ℕ) (hl : 3311 ≤ b) (hh : b < 3318) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3311 ∨ b = 3312 ∨ b = 3313 ∨ b = 3314 ∨ b = 3315 ∨ b = 3316 ∨ b = 3317 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3311
  · exact block_3312
  · exact block_3313
  · exact block_3314
  · exact block_3315
  · exact block_3316
  · exact block_3317

end BFAsymptotic.ExactNode.CachedNode15Sorted
