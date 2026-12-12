import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3420 : block 3420 = true := by decide +kernel
private theorem block_3421 : block 3421 = true := by decide +kernel
private theorem block_3422 : block 3422 = true := by decide +kernel
private theorem block_3423 : block 3423 = true := by decide +kernel
private theorem block_3424 : block 3424 = true := by decide +kernel
private theorem block_3425 : block 3425 = true := by decide +kernel
private theorem block_3426 : block 3426 = true := by decide +kernel
private theorem block_3427 : block 3427 = true := by decide +kernel
private theorem block_3428 : block 3428 = true := by decide +kernel

theorem checked_S380 (b : ℕ) (hl : 3420 ≤ b) (hh : b < 3429) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3420 ∨ b = 3421 ∨ b = 3422 ∨ b = 3423 ∨ b = 3424 ∨ b = 3425 ∨ b = 3426 ∨ b = 3427 ∨ b = 3428 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3420
  · exact block_3421
  · exact block_3422
  · exact block_3423
  · exact block_3424
  · exact block_3425
  · exact block_3426
  · exact block_3427
  · exact block_3428

end BFAsymptotic.ExactNode.CachedNode16
