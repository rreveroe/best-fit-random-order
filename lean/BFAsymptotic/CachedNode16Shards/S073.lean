import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_657 : block 657 = true := by decide +kernel
private theorem block_658 : block 658 = true := by decide +kernel
private theorem block_659 : block 659 = true := by decide +kernel
private theorem block_660 : block 660 = true := by decide +kernel
private theorem block_661 : block 661 = true := by decide +kernel
private theorem block_662 : block 662 = true := by decide +kernel
private theorem block_663 : block 663 = true := by decide +kernel
private theorem block_664 : block 664 = true := by decide +kernel
private theorem block_665 : block 665 = true := by decide +kernel

theorem checked_S073 (b : ℕ) (hl : 657 ≤ b) (hh : b < 666) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 657 ∨ b = 658 ∨ b = 659 ∨ b = 660 ∨ b = 661 ∨ b = 662 ∨ b = 663 ∨ b = 664 ∨ b = 665 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_657
  · exact block_658
  · exact block_659
  · exact block_660
  · exact block_661
  · exact block_662
  · exact block_663
  · exact block_664
  · exact block_665

end BFAsymptotic.ExactNode.CachedNode16
