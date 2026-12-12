import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4284 : block 4284 = true := by decide +kernel
private theorem block_4285 : block 4285 = true := by decide +kernel
private theorem block_4286 : block 4286 = true := by decide +kernel
private theorem block_4287 : block 4287 = true := by decide +kernel
private theorem block_4288 : block 4288 = true := by decide +kernel
private theorem block_4289 : block 4289 = true := by decide +kernel
private theorem block_4290 : block 4290 = true := by decide +kernel
private theorem block_4291 : block 4291 = true := by decide +kernel
private theorem block_4292 : block 4292 = true := by decide +kernel

theorem checked_S476 (b : ℕ) (hl : 4284 ≤ b) (hh : b < 4293) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4284 ∨ b = 4285 ∨ b = 4286 ∨ b = 4287 ∨ b = 4288 ∨ b = 4289 ∨ b = 4290 ∨ b = 4291 ∨ b = 4292 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4284
  · exact block_4285
  · exact block_4286
  · exact block_4287
  · exact block_4288
  · exact block_4289
  · exact block_4290
  · exact block_4291
  · exact block_4292

end BFAsymptotic.ExactNode.CachedNode16
