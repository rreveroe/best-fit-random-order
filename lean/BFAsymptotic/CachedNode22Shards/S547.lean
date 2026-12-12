import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7658 : block 7658 = true := by decide +kernel
private theorem block_7659 : block 7659 = true := by decide +kernel
private theorem block_7660 : block 7660 = true := by decide +kernel
private theorem block_7661 : block 7661 = true := by decide +kernel
private theorem block_7662 : block 7662 = true := by decide +kernel
private theorem block_7663 : block 7663 = true := by decide +kernel
private theorem block_7664 : block 7664 = true := by decide +kernel
private theorem block_7665 : block 7665 = true := by decide +kernel
private theorem block_7666 : block 7666 = true := by decide +kernel
private theorem block_7667 : block 7667 = true := by decide +kernel
private theorem block_7668 : block 7668 = true := by decide +kernel
private theorem block_7669 : block 7669 = true := by decide +kernel
private theorem block_7670 : block 7670 = true := by decide +kernel
private theorem block_7671 : block 7671 = true := by decide +kernel

theorem checked_S547 (b : ℕ) (hl : 7658 ≤ b) (hh : b < 7672) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7658 ∨ b = 7659 ∨ b = 7660 ∨ b = 7661 ∨ b = 7662 ∨ b = 7663 ∨ b = 7664 ∨ b = 7665 ∨ b = 7666 ∨ b = 7667 ∨ b = 7668 ∨ b = 7669 ∨ b = 7670 ∨ b = 7671 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7658
  · exact block_7659
  · exact block_7660
  · exact block_7661
  · exact block_7662
  · exact block_7663
  · exact block_7664
  · exact block_7665
  · exact block_7666
  · exact block_7667
  · exact block_7668
  · exact block_7669
  · exact block_7670
  · exact block_7671

end BFAsymptotic.ExactNode.CachedNode22
