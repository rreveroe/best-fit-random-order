import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_684 : block 684 = true := by decide +kernel
private theorem block_685 : block 685 = true := by decide +kernel
private theorem block_686 : block 686 = true := by decide +kernel
private theorem block_687 : block 687 = true := by decide +kernel
private theorem block_688 : block 688 = true := by decide +kernel
private theorem block_689 : block 689 = true := by decide +kernel
private theorem block_690 : block 690 = true := by decide +kernel
private theorem block_691 : block 691 = true := by decide +kernel
private theorem block_692 : block 692 = true := by decide +kernel

theorem checked_S076 (b : ℕ) (hl : 684 ≤ b) (hh : b < 693) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 684 ∨ b = 685 ∨ b = 686 ∨ b = 687 ∨ b = 688 ∨ b = 689 ∨ b = 690 ∨ b = 691 ∨ b = 692 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_684
  · exact block_685
  · exact block_686
  · exact block_687
  · exact block_688
  · exact block_689
  · exact block_690
  · exact block_691
  · exact block_692

end BFAsymptotic.ExactNode.CachedNode16
