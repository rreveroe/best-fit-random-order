import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9660 : block 9660 = true := by decide +kernel
private theorem block_9661 : block 9661 = true := by decide +kernel
private theorem block_9662 : block 9662 = true := by decide +kernel
private theorem block_9663 : block 9663 = true := by decide +kernel
private theorem block_9664 : block 9664 = true := by decide +kernel
private theorem block_9665 : block 9665 = true := by decide +kernel
private theorem block_9666 : block 9666 = true := by decide +kernel
private theorem block_9667 : block 9667 = true := by decide +kernel
private theorem block_9668 : block 9668 = true := by decide +kernel
private theorem block_9669 : block 9669 = true := by decide +kernel
private theorem block_9670 : block 9670 = true := by decide +kernel
private theorem block_9671 : block 9671 = true := by decide +kernel
private theorem block_9672 : block 9672 = true := by decide +kernel
private theorem block_9673 : block 9673 = true := by decide +kernel

theorem checked_S690 (b : ℕ) (hl : 9660 ≤ b) (hh : b < 9674) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9660 ∨ b = 9661 ∨ b = 9662 ∨ b = 9663 ∨ b = 9664 ∨ b = 9665 ∨ b = 9666 ∨ b = 9667 ∨ b = 9668 ∨ b = 9669 ∨ b = 9670 ∨ b = 9671 ∨ b = 9672 ∨ b = 9673 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9660
  · exact block_9661
  · exact block_9662
  · exact block_9663
  · exact block_9664
  · exact block_9665
  · exact block_9666
  · exact block_9667
  · exact block_9668
  · exact block_9669
  · exact block_9670
  · exact block_9671
  · exact block_9672
  · exact block_9673

end BFAsymptotic.ExactNode.CachedNode22
