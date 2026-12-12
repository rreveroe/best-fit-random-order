import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3080 : block 3080 = true := by decide +kernel
private theorem block_3081 : block 3081 = true := by decide +kernel
private theorem block_3082 : block 3082 = true := by decide +kernel
private theorem block_3083 : block 3083 = true := by decide +kernel
private theorem block_3084 : block 3084 = true := by decide +kernel
private theorem block_3085 : block 3085 = true := by decide +kernel
private theorem block_3086 : block 3086 = true := by decide +kernel
private theorem block_3087 : block 3087 = true := by decide +kernel
private theorem block_3088 : block 3088 = true := by decide +kernel
private theorem block_3089 : block 3089 = true := by decide +kernel
private theorem block_3090 : block 3090 = true := by decide +kernel
private theorem block_3091 : block 3091 = true := by decide +kernel
private theorem block_3092 : block 3092 = true := by decide +kernel
private theorem block_3093 : block 3093 = true := by decide +kernel

theorem checked_S220 (b : ℕ) (hl : 3080 ≤ b) (hh : b < 3094) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3080 ∨ b = 3081 ∨ b = 3082 ∨ b = 3083 ∨ b = 3084 ∨ b = 3085 ∨ b = 3086 ∨ b = 3087 ∨ b = 3088 ∨ b = 3089 ∨ b = 3090 ∨ b = 3091 ∨ b = 3092 ∨ b = 3093 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3080
  · exact block_3081
  · exact block_3082
  · exact block_3083
  · exact block_3084
  · exact block_3085
  · exact block_3086
  · exact block_3087
  · exact block_3088
  · exact block_3089
  · exact block_3090
  · exact block_3091
  · exact block_3092
  · exact block_3093

end BFAsymptotic.ExactNode.CachedNode22
