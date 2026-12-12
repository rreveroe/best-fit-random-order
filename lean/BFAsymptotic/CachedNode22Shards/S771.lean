import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10794 : block 10794 = true := by decide +kernel
private theorem block_10795 : block 10795 = true := by decide +kernel
private theorem block_10796 : block 10796 = true := by decide +kernel
private theorem block_10797 : block 10797 = true := by decide +kernel
private theorem block_10798 : block 10798 = true := by decide +kernel
private theorem block_10799 : block 10799 = true := by decide +kernel
private theorem block_10800 : block 10800 = true := by decide +kernel
private theorem block_10801 : block 10801 = true := by decide +kernel
private theorem block_10802 : block 10802 = true := by decide +kernel
private theorem block_10803 : block 10803 = true := by decide +kernel
private theorem block_10804 : block 10804 = true := by decide +kernel
private theorem block_10805 : block 10805 = true := by decide +kernel
private theorem block_10806 : block 10806 = true := by decide +kernel
private theorem block_10807 : block 10807 = true := by decide +kernel

theorem checked_S771 (b : ℕ) (hl : 10794 ≤ b) (hh : b < 10808) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10794 ∨ b = 10795 ∨ b = 10796 ∨ b = 10797 ∨ b = 10798 ∨ b = 10799 ∨ b = 10800 ∨ b = 10801 ∨ b = 10802 ∨ b = 10803 ∨ b = 10804 ∨ b = 10805 ∨ b = 10806 ∨ b = 10807 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10794
  · exact block_10795
  · exact block_10796
  · exact block_10797
  · exact block_10798
  · exact block_10799
  · exact block_10800
  · exact block_10801
  · exact block_10802
  · exact block_10803
  · exact block_10804
  · exact block_10805
  · exact block_10806
  · exact block_10807

end BFAsymptotic.ExactNode.CachedNode22
