import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3186 : block 3186 = true := by decide +kernel
private theorem block_3187 : block 3187 = true := by decide +kernel
private theorem block_3188 : block 3188 = true := by decide +kernel
private theorem block_3189 : block 3189 = true := by decide +kernel
private theorem block_3190 : block 3190 = true := by decide +kernel
private theorem block_3191 : block 3191 = true := by decide +kernel
private theorem block_3192 : block 3192 = true := by decide +kernel
private theorem block_3193 : block 3193 = true := by decide +kernel
private theorem block_3194 : block 3194 = true := by decide +kernel

theorem checked_S354 (b : ℕ) (hl : 3186 ≤ b) (hh : b < 3195) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3186 ∨ b = 3187 ∨ b = 3188 ∨ b = 3189 ∨ b = 3190 ∨ b = 3191 ∨ b = 3192 ∨ b = 3193 ∨ b = 3194 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3186
  · exact block_3187
  · exact block_3188
  · exact block_3189
  · exact block_3190
  · exact block_3191
  · exact block_3192
  · exact block_3193
  · exact block_3194

end BFAsymptotic.ExactNode.CachedNode16
