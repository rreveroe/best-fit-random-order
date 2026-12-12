import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3366 : block 3366 = true := by decide +kernel
private theorem block_3367 : block 3367 = true := by decide +kernel
private theorem block_3368 : block 3368 = true := by decide +kernel
private theorem block_3369 : block 3369 = true := by decide +kernel
private theorem block_3370 : block 3370 = true := by decide +kernel
private theorem block_3371 : block 3371 = true := by decide +kernel
private theorem block_3372 : block 3372 = true := by decide +kernel
private theorem block_3373 : block 3373 = true := by decide +kernel
private theorem block_3374 : block 3374 = true := by decide +kernel

theorem checked_S374 (b : ℕ) (hl : 3366 ≤ b) (hh : b < 3375) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3366 ∨ b = 3367 ∨ b = 3368 ∨ b = 3369 ∨ b = 3370 ∨ b = 3371 ∨ b = 3372 ∨ b = 3373 ∨ b = 3374 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3366
  · exact block_3367
  · exact block_3368
  · exact block_3369
  · exact block_3370
  · exact block_3371
  · exact block_3372
  · exact block_3373
  · exact block_3374

end BFAsymptotic.ExactNode.CachedNode16
