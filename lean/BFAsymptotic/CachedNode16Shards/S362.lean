import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3258 : block 3258 = true := by decide +kernel
private theorem block_3259 : block 3259 = true := by decide +kernel
private theorem block_3260 : block 3260 = true := by decide +kernel
private theorem block_3261 : block 3261 = true := by decide +kernel
private theorem block_3262 : block 3262 = true := by decide +kernel
private theorem block_3263 : block 3263 = true := by decide +kernel
private theorem block_3264 : block 3264 = true := by decide +kernel
private theorem block_3265 : block 3265 = true := by decide +kernel
private theorem block_3266 : block 3266 = true := by decide +kernel

theorem checked_S362 (b : ℕ) (hl : 3258 ≤ b) (hh : b < 3267) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3258 ∨ b = 3259 ∨ b = 3260 ∨ b = 3261 ∨ b = 3262 ∨ b = 3263 ∨ b = 3264 ∨ b = 3265 ∨ b = 3266 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3258
  · exact block_3259
  · exact block_3260
  · exact block_3261
  · exact block_3262
  · exact block_3263
  · exact block_3264
  · exact block_3265
  · exact block_3266

end BFAsymptotic.ExactNode.CachedNode16
