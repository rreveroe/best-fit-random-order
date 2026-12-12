import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_704 : block 704 = true := by decide +kernel
private theorem block_705 : block 705 = true := by decide +kernel
private theorem block_706 : block 706 = true := by decide +kernel
private theorem block_707 : block 707 = true := by decide +kernel
private theorem block_708 : block 708 = true := by decide +kernel
private theorem block_709 : block 709 = true := by decide +kernel
private theorem block_710 : block 710 = true := by decide +kernel
private theorem block_711 : block 711 = true := by decide +kernel

theorem checked_S088 (b : ℕ) (hl : 704 ≤ b) (hh : b < 712) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 704 ∨ b = 705 ∨ b = 706 ∨ b = 707 ∨ b = 708 ∨ b = 709 ∨ b = 710 ∨ b = 711 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_704
  · exact block_705
  · exact block_706
  · exact block_707
  · exact block_708
  · exact block_709
  · exact block_710
  · exact block_711

end BFAsymptotic.ExactNode.CachedNode10
