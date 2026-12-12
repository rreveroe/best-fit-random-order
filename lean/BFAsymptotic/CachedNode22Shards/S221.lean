import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3094 : block 3094 = true := by decide +kernel
private theorem block_3095 : block 3095 = true := by decide +kernel
private theorem block_3096 : block 3096 = true := by decide +kernel
private theorem block_3097 : block 3097 = true := by decide +kernel
private theorem block_3098 : block 3098 = true := by decide +kernel
private theorem block_3099 : block 3099 = true := by decide +kernel
private theorem block_3100 : block 3100 = true := by decide +kernel
private theorem block_3101 : block 3101 = true := by decide +kernel
private theorem block_3102 : block 3102 = true := by decide +kernel
private theorem block_3103 : block 3103 = true := by decide +kernel
private theorem block_3104 : block 3104 = true := by decide +kernel
private theorem block_3105 : block 3105 = true := by decide +kernel
private theorem block_3106 : block 3106 = true := by decide +kernel
private theorem block_3107 : block 3107 = true := by decide +kernel

theorem checked_S221 (b : ℕ) (hl : 3094 ≤ b) (hh : b < 3108) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3094 ∨ b = 3095 ∨ b = 3096 ∨ b = 3097 ∨ b = 3098 ∨ b = 3099 ∨ b = 3100 ∨ b = 3101 ∨ b = 3102 ∨ b = 3103 ∨ b = 3104 ∨ b = 3105 ∨ b = 3106 ∨ b = 3107 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3094
  · exact block_3095
  · exact block_3096
  · exact block_3097
  · exact block_3098
  · exact block_3099
  · exact block_3100
  · exact block_3101
  · exact block_3102
  · exact block_3103
  · exact block_3104
  · exact block_3105
  · exact block_3106
  · exact block_3107

end BFAsymptotic.ExactNode.CachedNode22
