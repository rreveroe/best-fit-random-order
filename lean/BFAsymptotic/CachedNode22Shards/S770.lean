import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10780 : block 10780 = true := by decide +kernel
private theorem block_10781 : block 10781 = true := by decide +kernel
private theorem block_10782 : block 10782 = true := by decide +kernel
private theorem block_10783 : block 10783 = true := by decide +kernel
private theorem block_10784 : block 10784 = true := by decide +kernel
private theorem block_10785 : block 10785 = true := by decide +kernel
private theorem block_10786 : block 10786 = true := by decide +kernel
private theorem block_10787 : block 10787 = true := by decide +kernel
private theorem block_10788 : block 10788 = true := by decide +kernel
private theorem block_10789 : block 10789 = true := by decide +kernel
private theorem block_10790 : block 10790 = true := by decide +kernel
private theorem block_10791 : block 10791 = true := by decide +kernel
private theorem block_10792 : block 10792 = true := by decide +kernel
private theorem block_10793 : block 10793 = true := by decide +kernel

theorem checked_S770 (b : ℕ) (hl : 10780 ≤ b) (hh : b < 10794) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10780 ∨ b = 10781 ∨ b = 10782 ∨ b = 10783 ∨ b = 10784 ∨ b = 10785 ∨ b = 10786 ∨ b = 10787 ∨ b = 10788 ∨ b = 10789 ∨ b = 10790 ∨ b = 10791 ∨ b = 10792 ∨ b = 10793 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10780
  · exact block_10781
  · exact block_10782
  · exact block_10783
  · exact block_10784
  · exact block_10785
  · exact block_10786
  · exact block_10787
  · exact block_10788
  · exact block_10789
  · exact block_10790
  · exact block_10791
  · exact block_10792
  · exact block_10793

end BFAsymptotic.ExactNode.CachedNode22
