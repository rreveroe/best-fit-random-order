import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3609 : block 3609 = true := by decide +kernel
private theorem block_3610 : block 3610 = true := by decide +kernel
private theorem block_3611 : block 3611 = true := by decide +kernel
private theorem block_3612 : block 3612 = true := by decide +kernel
private theorem block_3613 : block 3613 = true := by decide +kernel
private theorem block_3614 : block 3614 = true := by decide +kernel
private theorem block_3615 : block 3615 = true := by decide +kernel
private theorem block_3616 : block 3616 = true := by decide +kernel
private theorem block_3617 : block 3617 = true := by decide +kernel

theorem checked_S401 (b : ℕ) (hl : 3609 ≤ b) (hh : b < 3618) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3609 ∨ b = 3610 ∨ b = 3611 ∨ b = 3612 ∨ b = 3613 ∨ b = 3614 ∨ b = 3615 ∨ b = 3616 ∨ b = 3617 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3609
  · exact block_3610
  · exact block_3611
  · exact block_3612
  · exact block_3613
  · exact block_3614
  · exact block_3615
  · exact block_3616
  · exact block_3617

end BFAsymptotic.ExactNode.CachedNode16
