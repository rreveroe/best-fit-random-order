import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_808 : block 808 = true := by decide +kernel
private theorem block_809 : block 809 = true := by decide +kernel
private theorem block_810 : block 810 = true := by decide +kernel
private theorem block_811 : block 811 = true := by decide +kernel
private theorem block_812 : block 812 = true := by decide +kernel
private theorem block_813 : block 813 = true := by decide +kernel
private theorem block_814 : block 814 = true := by decide +kernel
private theorem block_815 : block 815 = true := by decide +kernel

theorem checked_S101 (b : ℕ) (hl : 808 ≤ b) (hh : b < 816) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 808 ∨ b = 809 ∨ b = 810 ∨ b = 811 ∨ b = 812 ∨ b = 813 ∨ b = 814 ∨ b = 815 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_808
  · exact block_809
  · exact block_810
  · exact block_811
  · exact block_812
  · exact block_813
  · exact block_814
  · exact block_815

end BFAsymptotic.ExactNode.CachedNode10
