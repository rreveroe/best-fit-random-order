import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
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
private theorem block_3094 : block 3094 = true := by decide +kernel
private theorem block_3095 : block 3095 = true := by decide +kernel

theorem checked_S343 (b : ℕ) (hl : 3087 ≤ b) (hh : b < 3096) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3087 ∨ b = 3088 ∨ b = 3089 ∨ b = 3090 ∨ b = 3091 ∨ b = 3092 ∨ b = 3093 ∨ b = 3094 ∨ b = 3095 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3087
  · exact block_3088
  · exact block_3089
  · exact block_3090
  · exact block_3091
  · exact block_3092
  · exact block_3093
  · exact block_3094
  · exact block_3095

end BFAsymptotic.ExactNode.CachedNode16
