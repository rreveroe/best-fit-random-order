import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3105 : block 3105 = true := by decide +kernel
private theorem block_3106 : block 3106 = true := by decide +kernel
private theorem block_3107 : block 3107 = true := by decide +kernel
private theorem block_3108 : block 3108 = true := by decide +kernel
private theorem block_3109 : block 3109 = true := by decide +kernel
private theorem block_3110 : block 3110 = true := by decide +kernel
private theorem block_3111 : block 3111 = true := by decide +kernel
private theorem block_3112 : block 3112 = true := by decide +kernel
private theorem block_3113 : block 3113 = true := by decide +kernel

theorem checked_S345 (b : ℕ) (hl : 3105 ≤ b) (hh : b < 3114) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3105 ∨ b = 3106 ∨ b = 3107 ∨ b = 3108 ∨ b = 3109 ∨ b = 3110 ∨ b = 3111 ∨ b = 3112 ∨ b = 3113 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3105
  · exact block_3106
  · exact block_3107
  · exact block_3108
  · exact block_3109
  · exact block_3110
  · exact block_3111
  · exact block_3112
  · exact block_3113

end BFAsymptotic.ExactNode.CachedNode16
