import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3078 : block 3078 = true := by decide +kernel
private theorem block_3079 : block 3079 = true := by decide +kernel
private theorem block_3080 : block 3080 = true := by decide +kernel
private theorem block_3081 : block 3081 = true := by decide +kernel
private theorem block_3082 : block 3082 = true := by decide +kernel
private theorem block_3083 : block 3083 = true := by decide +kernel
private theorem block_3084 : block 3084 = true := by decide +kernel
private theorem block_3085 : block 3085 = true := by decide +kernel
private theorem block_3086 : block 3086 = true := by decide +kernel

theorem checked_S342 (b : ℕ) (hl : 3078 ≤ b) (hh : b < 3087) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3078 ∨ b = 3079 ∨ b = 3080 ∨ b = 3081 ∨ b = 3082 ∨ b = 3083 ∨ b = 3084 ∨ b = 3085 ∨ b = 3086 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3078
  · exact block_3079
  · exact block_3080
  · exact block_3081
  · exact block_3082
  · exact block_3083
  · exact block_3084
  · exact block_3085
  · exact block_3086

end BFAsymptotic.ExactNode.CachedNode16
