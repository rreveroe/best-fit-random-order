import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3411 : block 3411 = true := by decide +kernel
private theorem block_3412 : block 3412 = true := by decide +kernel
private theorem block_3413 : block 3413 = true := by decide +kernel
private theorem block_3414 : block 3414 = true := by decide +kernel
private theorem block_3415 : block 3415 = true := by decide +kernel
private theorem block_3416 : block 3416 = true := by decide +kernel
private theorem block_3417 : block 3417 = true := by decide +kernel
private theorem block_3418 : block 3418 = true := by decide +kernel
private theorem block_3419 : block 3419 = true := by decide +kernel

theorem checked_S379 (b : ℕ) (hl : 3411 ≤ b) (hh : b < 3420) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3411 ∨ b = 3412 ∨ b = 3413 ∨ b = 3414 ∨ b = 3415 ∨ b = 3416 ∨ b = 3417 ∨ b = 3418 ∨ b = 3419 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3411
  · exact block_3412
  · exact block_3413
  · exact block_3414
  · exact block_3415
  · exact block_3416
  · exact block_3417
  · exact block_3418
  · exact block_3419

end BFAsymptotic.ExactNode.CachedNode16
