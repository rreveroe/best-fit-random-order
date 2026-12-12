import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3294 : block 3294 = true := by decide +kernel
private theorem block_3295 : block 3295 = true := by decide +kernel
private theorem block_3296 : block 3296 = true := by decide +kernel
private theorem block_3297 : block 3297 = true := by decide +kernel
private theorem block_3298 : block 3298 = true := by decide +kernel
private theorem block_3299 : block 3299 = true := by decide +kernel
private theorem block_3300 : block 3300 = true := by decide +kernel
private theorem block_3301 : block 3301 = true := by decide +kernel
private theorem block_3302 : block 3302 = true := by decide +kernel

theorem checked_S366 (b : ℕ) (hl : 3294 ≤ b) (hh : b < 3303) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3294 ∨ b = 3295 ∨ b = 3296 ∨ b = 3297 ∨ b = 3298 ∨ b = 3299 ∨ b = 3300 ∨ b = 3301 ∨ b = 3302 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3294
  · exact block_3295
  · exact block_3296
  · exact block_3297
  · exact block_3298
  · exact block_3299
  · exact block_3300
  · exact block_3301
  · exact block_3302

end BFAsymptotic.ExactNode.CachedNode16
