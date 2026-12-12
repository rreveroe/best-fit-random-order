import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9296 : block 9296 = true := by decide +kernel
private theorem block_9297 : block 9297 = true := by decide +kernel
private theorem block_9298 : block 9298 = true := by decide +kernel
private theorem block_9299 : block 9299 = true := by decide +kernel
private theorem block_9300 : block 9300 = true := by decide +kernel
private theorem block_9301 : block 9301 = true := by decide +kernel
private theorem block_9302 : block 9302 = true := by decide +kernel
private theorem block_9303 : block 9303 = true := by decide +kernel
private theorem block_9304 : block 9304 = true := by decide +kernel
private theorem block_9305 : block 9305 = true := by decide +kernel
private theorem block_9306 : block 9306 = true := by decide +kernel
private theorem block_9307 : block 9307 = true := by decide +kernel
private theorem block_9308 : block 9308 = true := by decide +kernel
private theorem block_9309 : block 9309 = true := by decide +kernel

theorem checked_S664 (b : ℕ) (hl : 9296 ≤ b) (hh : b < 9310) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9296 ∨ b = 9297 ∨ b = 9298 ∨ b = 9299 ∨ b = 9300 ∨ b = 9301 ∨ b = 9302 ∨ b = 9303 ∨ b = 9304 ∨ b = 9305 ∨ b = 9306 ∨ b = 9307 ∨ b = 9308 ∨ b = 9309 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9296
  · exact block_9297
  · exact block_9298
  · exact block_9299
  · exact block_9300
  · exact block_9301
  · exact block_9302
  · exact block_9303
  · exact block_9304
  · exact block_9305
  · exact block_9306
  · exact block_9307
  · exact block_9308
  · exact block_9309

end BFAsymptotic.ExactNode.CachedNode22
