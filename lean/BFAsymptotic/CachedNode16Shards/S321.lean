import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2889 : block 2889 = true := by decide +kernel
private theorem block_2890 : block 2890 = true := by decide +kernel
private theorem block_2891 : block 2891 = true := by decide +kernel
private theorem block_2892 : block 2892 = true := by decide +kernel
private theorem block_2893 : block 2893 = true := by decide +kernel
private theorem block_2894 : block 2894 = true := by decide +kernel
private theorem block_2895 : block 2895 = true := by decide +kernel
private theorem block_2896 : block 2896 = true := by decide +kernel
private theorem block_2897 : block 2897 = true := by decide +kernel

theorem checked_S321 (b : ℕ) (hl : 2889 ≤ b) (hh : b < 2898) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2889 ∨ b = 2890 ∨ b = 2891 ∨ b = 2892 ∨ b = 2893 ∨ b = 2894 ∨ b = 2895 ∨ b = 2896 ∨ b = 2897 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2889
  · exact block_2890
  · exact block_2891
  · exact block_2892
  · exact block_2893
  · exact block_2894
  · exact block_2895
  · exact block_2896
  · exact block_2897

end BFAsymptotic.ExactNode.CachedNode16
