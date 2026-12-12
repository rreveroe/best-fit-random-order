import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2884 : block 2884 = true := by decide +kernel
private theorem block_2885 : block 2885 = true := by decide +kernel
private theorem block_2886 : block 2886 = true := by decide +kernel
private theorem block_2887 : block 2887 = true := by decide +kernel
private theorem block_2888 : block 2888 = true := by decide +kernel
private theorem block_2889 : block 2889 = true := by decide +kernel
private theorem block_2890 : block 2890 = true := by decide +kernel
private theorem block_2891 : block 2891 = true := by decide +kernel
private theorem block_2892 : block 2892 = true := by decide +kernel
private theorem block_2893 : block 2893 = true := by decide +kernel
private theorem block_2894 : block 2894 = true := by decide +kernel
private theorem block_2895 : block 2895 = true := by decide +kernel
private theorem block_2896 : block 2896 = true := by decide +kernel
private theorem block_2897 : block 2897 = true := by decide +kernel

theorem checked_S206 (b : ℕ) (hl : 2884 ≤ b) (hh : b < 2898) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2884 ∨ b = 2885 ∨ b = 2886 ∨ b = 2887 ∨ b = 2888 ∨ b = 2889 ∨ b = 2890 ∨ b = 2891 ∨ b = 2892 ∨ b = 2893 ∨ b = 2894 ∨ b = 2895 ∨ b = 2896 ∨ b = 2897 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2884
  · exact block_2885
  · exact block_2886
  · exact block_2887
  · exact block_2888
  · exact block_2889
  · exact block_2890
  · exact block_2891
  · exact block_2892
  · exact block_2893
  · exact block_2894
  · exact block_2895
  · exact block_2896
  · exact block_2897

end BFAsymptotic.ExactNode.CachedNode22
