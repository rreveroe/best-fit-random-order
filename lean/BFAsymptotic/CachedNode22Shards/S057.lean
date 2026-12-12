import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_798 : block 798 = true := by decide +kernel
private theorem block_799 : block 799 = true := by decide +kernel
private theorem block_800 : block 800 = true := by decide +kernel
private theorem block_801 : block 801 = true := by decide +kernel
private theorem block_802 : block 802 = true := by decide +kernel
private theorem block_803 : block 803 = true := by decide +kernel
private theorem block_804 : block 804 = true := by decide +kernel
private theorem block_805 : block 805 = true := by decide +kernel
private theorem block_806 : block 806 = true := by decide +kernel
private theorem block_807 : block 807 = true := by decide +kernel
private theorem block_808 : block 808 = true := by decide +kernel
private theorem block_809 : block 809 = true := by decide +kernel
private theorem block_810 : block 810 = true := by decide +kernel
private theorem block_811 : block 811 = true := by decide +kernel

theorem checked_S057 (b : ℕ) (hl : 798 ≤ b) (hh : b < 812) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 798 ∨ b = 799 ∨ b = 800 ∨ b = 801 ∨ b = 802 ∨ b = 803 ∨ b = 804 ∨ b = 805 ∨ b = 806 ∨ b = 807 ∨ b = 808 ∨ b = 809 ∨ b = 810 ∨ b = 811 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_798
  · exact block_799
  · exact block_800
  · exact block_801
  · exact block_802
  · exact block_803
  · exact block_804
  · exact block_805
  · exact block_806
  · exact block_807
  · exact block_808
  · exact block_809
  · exact block_810
  · exact block_811

end BFAsymptotic.ExactNode.CachedNode22
