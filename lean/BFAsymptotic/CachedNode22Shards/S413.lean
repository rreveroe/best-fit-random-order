import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5782 : block 5782 = true := by decide +kernel
private theorem block_5783 : block 5783 = true := by decide +kernel
private theorem block_5784 : block 5784 = true := by decide +kernel
private theorem block_5785 : block 5785 = true := by decide +kernel
private theorem block_5786 : block 5786 = true := by decide +kernel
private theorem block_5787 : block 5787 = true := by decide +kernel
private theorem block_5788 : block 5788 = true := by decide +kernel
private theorem block_5789 : block 5789 = true := by decide +kernel
private theorem block_5790 : block 5790 = true := by decide +kernel
private theorem block_5791 : block 5791 = true := by decide +kernel
private theorem block_5792 : block 5792 = true := by decide +kernel
private theorem block_5793 : block 5793 = true := by decide +kernel
private theorem block_5794 : block 5794 = true := by decide +kernel
private theorem block_5795 : block 5795 = true := by decide +kernel

theorem checked_S413 (b : ℕ) (hl : 5782 ≤ b) (hh : b < 5796) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5782 ∨ b = 5783 ∨ b = 5784 ∨ b = 5785 ∨ b = 5786 ∨ b = 5787 ∨ b = 5788 ∨ b = 5789 ∨ b = 5790 ∨ b = 5791 ∨ b = 5792 ∨ b = 5793 ∨ b = 5794 ∨ b = 5795 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5782
  · exact block_5783
  · exact block_5784
  · exact block_5785
  · exact block_5786
  · exact block_5787
  · exact block_5788
  · exact block_5789
  · exact block_5790
  · exact block_5791
  · exact block_5792
  · exact block_5793
  · exact block_5794
  · exact block_5795

end BFAsymptotic.ExactNode.CachedNode22
