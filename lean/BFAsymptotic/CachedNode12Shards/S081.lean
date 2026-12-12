import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_810 : block 810 = true := by decide +kernel
private theorem block_811 : block 811 = true := by decide +kernel
private theorem block_812 : block 812 = true := by decide +kernel
private theorem block_813 : block 813 = true := by decide +kernel
private theorem block_814 : block 814 = true := by decide +kernel
private theorem block_815 : block 815 = true := by decide +kernel
private theorem block_816 : block 816 = true := by decide +kernel
private theorem block_817 : block 817 = true := by decide +kernel
private theorem block_818 : block 818 = true := by decide +kernel
private theorem block_819 : block 819 = true := by decide +kernel

theorem checked_S081 (b : ℕ) (hl : 810 ≤ b) (hh : b < 820) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 810 ∨ b = 811 ∨ b = 812 ∨ b = 813 ∨ b = 814 ∨ b = 815 ∨ b = 816 ∨ b = 817 ∨ b = 818 ∨ b = 819 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_810
  · exact block_811
  · exact block_812
  · exact block_813
  · exact block_814
  · exact block_815
  · exact block_816
  · exact block_817
  · exact block_818
  · exact block_819

end BFAsymptotic.ExactNode.CachedNode12
