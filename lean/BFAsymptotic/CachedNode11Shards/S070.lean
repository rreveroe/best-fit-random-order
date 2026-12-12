import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_700 : block 700 = true := by decide +kernel
private theorem block_701 : block 701 = true := by decide +kernel
private theorem block_702 : block 702 = true := by decide +kernel
private theorem block_703 : block 703 = true := by decide +kernel
private theorem block_704 : block 704 = true := by decide +kernel
private theorem block_705 : block 705 = true := by decide +kernel
private theorem block_706 : block 706 = true := by decide +kernel
private theorem block_707 : block 707 = true := by decide +kernel
private theorem block_708 : block 708 = true := by decide +kernel
private theorem block_709 : block 709 = true := by decide +kernel

theorem checked_S070 (b : ℕ) (hl : 700 ≤ b) (hh : b < 710) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 700 ∨ b = 701 ∨ b = 702 ∨ b = 703 ∨ b = 704 ∨ b = 705 ∨ b = 706 ∨ b = 707 ∨ b = 708 ∨ b = 709 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_700
  · exact block_701
  · exact block_702
  · exact block_703
  · exact block_704
  · exact block_705
  · exact block_706
  · exact block_707
  · exact block_708
  · exact block_709

end BFAsymptotic.ExactNode.CachedNode11
