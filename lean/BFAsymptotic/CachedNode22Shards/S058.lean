import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_812 : block 812 = true := by decide +kernel
private theorem block_813 : block 813 = true := by decide +kernel
private theorem block_814 : block 814 = true := by decide +kernel
private theorem block_815 : block 815 = true := by decide +kernel
private theorem block_816 : block 816 = true := by decide +kernel
private theorem block_817 : block 817 = true := by decide +kernel
private theorem block_818 : block 818 = true := by decide +kernel
private theorem block_819 : block 819 = true := by decide +kernel
private theorem block_820 : block 820 = true := by decide +kernel
private theorem block_821 : block 821 = true := by decide +kernel
private theorem block_822 : block 822 = true := by decide +kernel
private theorem block_823 : block 823 = true := by decide +kernel
private theorem block_824 : block 824 = true := by decide +kernel
private theorem block_825 : block 825 = true := by decide +kernel

theorem checked_S058 (b : ℕ) (hl : 812 ≤ b) (hh : b < 826) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 812 ∨ b = 813 ∨ b = 814 ∨ b = 815 ∨ b = 816 ∨ b = 817 ∨ b = 818 ∨ b = 819 ∨ b = 820 ∨ b = 821 ∨ b = 822 ∨ b = 823 ∨ b = 824 ∨ b = 825 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_812
  · exact block_813
  · exact block_814
  · exact block_815
  · exact block_816
  · exact block_817
  · exact block_818
  · exact block_819
  · exact block_820
  · exact block_821
  · exact block_822
  · exact block_823
  · exact block_824
  · exact block_825

end BFAsymptotic.ExactNode.CachedNode22
