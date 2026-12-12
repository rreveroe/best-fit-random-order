import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3416 : block 3416 = true := by decide +kernel
private theorem block_3417 : block 3417 = true := by decide +kernel
private theorem block_3418 : block 3418 = true := by decide +kernel
private theorem block_3419 : block 3419 = true := by decide +kernel
private theorem block_3420 : block 3420 = true := by decide +kernel
private theorem block_3421 : block 3421 = true := by decide +kernel
private theorem block_3422 : block 3422 = true := by decide +kernel
private theorem block_3423 : block 3423 = true := by decide +kernel
private theorem block_3424 : block 3424 = true := by decide +kernel
private theorem block_3425 : block 3425 = true := by decide +kernel
private theorem block_3426 : block 3426 = true := by decide +kernel
private theorem block_3427 : block 3427 = true := by decide +kernel
private theorem block_3428 : block 3428 = true := by decide +kernel
private theorem block_3429 : block 3429 = true := by decide +kernel

theorem checked_S244 (b : ℕ) (hl : 3416 ≤ b) (hh : b < 3430) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3416 ∨ b = 3417 ∨ b = 3418 ∨ b = 3419 ∨ b = 3420 ∨ b = 3421 ∨ b = 3422 ∨ b = 3423 ∨ b = 3424 ∨ b = 3425 ∨ b = 3426 ∨ b = 3427 ∨ b = 3428 ∨ b = 3429 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3416
  · exact block_3417
  · exact block_3418
  · exact block_3419
  · exact block_3420
  · exact block_3421
  · exact block_3422
  · exact block_3423
  · exact block_3424
  · exact block_3425
  · exact block_3426
  · exact block_3427
  · exact block_3428
  · exact block_3429

end BFAsymptotic.ExactNode.CachedNode22
