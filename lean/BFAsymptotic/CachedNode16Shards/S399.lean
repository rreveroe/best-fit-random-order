import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3591 : block 3591 = true := by decide +kernel
private theorem block_3592 : block 3592 = true := by decide +kernel
private theorem block_3593 : block 3593 = true := by decide +kernel
private theorem block_3594 : block 3594 = true := by decide +kernel
private theorem block_3595 : block 3595 = true := by decide +kernel
private theorem block_3596 : block 3596 = true := by decide +kernel
private theorem block_3597 : block 3597 = true := by decide +kernel
private theorem block_3598 : block 3598 = true := by decide +kernel
private theorem block_3599 : block 3599 = true := by decide +kernel

theorem checked_S399 (b : ℕ) (hl : 3591 ≤ b) (hh : b < 3600) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3591 ∨ b = 3592 ∨ b = 3593 ∨ b = 3594 ∨ b = 3595 ∨ b = 3596 ∨ b = 3597 ∨ b = 3598 ∨ b = 3599 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3591
  · exact block_3592
  · exact block_3593
  · exact block_3594
  · exact block_3595
  · exact block_3596
  · exact block_3597
  · exact block_3598
  · exact block_3599

end BFAsymptotic.ExactNode.CachedNode16
