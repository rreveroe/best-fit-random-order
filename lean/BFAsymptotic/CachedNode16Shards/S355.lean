import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3195 : block 3195 = true := by decide +kernel
private theorem block_3196 : block 3196 = true := by decide +kernel
private theorem block_3197 : block 3197 = true := by decide +kernel
private theorem block_3198 : block 3198 = true := by decide +kernel
private theorem block_3199 : block 3199 = true := by decide +kernel
private theorem block_3200 : block 3200 = true := by decide +kernel
private theorem block_3201 : block 3201 = true := by decide +kernel
private theorem block_3202 : block 3202 = true := by decide +kernel
private theorem block_3203 : block 3203 = true := by decide +kernel

theorem checked_S355 (b : ℕ) (hl : 3195 ≤ b) (hh : b < 3204) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3195 ∨ b = 3196 ∨ b = 3197 ∨ b = 3198 ∨ b = 3199 ∨ b = 3200 ∨ b = 3201 ∨ b = 3202 ∨ b = 3203 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3195
  · exact block_3196
  · exact block_3197
  · exact block_3198
  · exact block_3199
  · exact block_3200
  · exact block_3201
  · exact block_3202
  · exact block_3203

end BFAsymptotic.ExactNode.CachedNode16
