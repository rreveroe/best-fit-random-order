import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3537 : block 3537 = true := by decide +kernel
private theorem block_3538 : block 3538 = true := by decide +kernel
private theorem block_3539 : block 3539 = true := by decide +kernel
private theorem block_3540 : block 3540 = true := by decide +kernel
private theorem block_3541 : block 3541 = true := by decide +kernel
private theorem block_3542 : block 3542 = true := by decide +kernel
private theorem block_3543 : block 3543 = true := by decide +kernel
private theorem block_3544 : block 3544 = true := by decide +kernel
private theorem block_3545 : block 3545 = true := by decide +kernel

theorem checked_S393 (b : ℕ) (hl : 3537 ≤ b) (hh : b < 3546) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3537 ∨ b = 3538 ∨ b = 3539 ∨ b = 3540 ∨ b = 3541 ∨ b = 3542 ∨ b = 3543 ∨ b = 3544 ∨ b = 3545 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3537
  · exact block_3538
  · exact block_3539
  · exact block_3540
  · exact block_3541
  · exact block_3542
  · exact block_3543
  · exact block_3544
  · exact block_3545

end BFAsymptotic.ExactNode.CachedNode16
