import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3087 : block 3087 = true := by decide +kernel
private theorem block_3088 : block 3088 = true := by decide +kernel
private theorem block_3089 : block 3089 = true := by decide +kernel
private theorem block_3090 : block 3090 = true := by decide +kernel
private theorem block_3091 : block 3091 = true := by decide +kernel
private theorem block_3092 : block 3092 = true := by decide +kernel
private theorem block_3093 : block 3093 = true := by decide +kernel

theorem checked_S441 (b : ℕ) (hl : 3087 ≤ b) (hh : b < 3094) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3087 ∨ b = 3088 ∨ b = 3089 ∨ b = 3090 ∨ b = 3091 ∨ b = 3092 ∨ b = 3093 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3087
  · exact block_3088
  · exact block_3089
  · exact block_3090
  · exact block_3091
  · exact block_3092
  · exact block_3093

end BFAsymptotic.ExactNode.CachedNode15Sorted
