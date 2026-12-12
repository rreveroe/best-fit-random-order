import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_680 : block 680 = true := by decide +kernel
private theorem block_681 : block 681 = true := by decide +kernel
private theorem block_682 : block 682 = true := by decide +kernel
private theorem block_683 : block 683 = true := by decide +kernel
private theorem block_684 : block 684 = true := by decide +kernel
private theorem block_685 : block 685 = true := by decide +kernel
private theorem block_686 : block 686 = true := by decide +kernel
private theorem block_687 : block 687 = true := by decide +kernel
private theorem block_688 : block 688 = true := by decide +kernel
private theorem block_689 : block 689 = true := by decide +kernel

theorem checked_S068 (b : ℕ) (hl : 680 ≤ b) (hh : b < 690) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 680 ∨ b = 681 ∨ b = 682 ∨ b = 683 ∨ b = 684 ∨ b = 685 ∨ b = 686 ∨ b = 687 ∨ b = 688 ∨ b = 689 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_680
  · exact block_681
  · exact block_682
  · exact block_683
  · exact block_684
  · exact block_685
  · exact block_686
  · exact block_687
  · exact block_688
  · exact block_689

end BFAsymptotic.ExactNode.CachedNode11
