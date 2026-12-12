import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10290 : block 10290 = true := by decide +kernel
private theorem block_10291 : block 10291 = true := by decide +kernel
private theorem block_10292 : block 10292 = true := by decide +kernel
private theorem block_10293 : block 10293 = true := by decide +kernel
private theorem block_10294 : block 10294 = true := by decide +kernel
private theorem block_10295 : block 10295 = true := by decide +kernel
private theorem block_10296 : block 10296 = true := by decide +kernel
private theorem block_10297 : block 10297 = true := by decide +kernel
private theorem block_10298 : block 10298 = true := by decide +kernel
private theorem block_10299 : block 10299 = true := by decide +kernel
private theorem block_10300 : block 10300 = true := by decide +kernel
private theorem block_10301 : block 10301 = true := by decide +kernel
private theorem block_10302 : block 10302 = true := by decide +kernel
private theorem block_10303 : block 10303 = true := by decide +kernel

theorem checked_S735 (b : ℕ) (hl : 10290 ≤ b) (hh : b < 10304) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10290 ∨ b = 10291 ∨ b = 10292 ∨ b = 10293 ∨ b = 10294 ∨ b = 10295 ∨ b = 10296 ∨ b = 10297 ∨ b = 10298 ∨ b = 10299 ∨ b = 10300 ∨ b = 10301 ∨ b = 10302 ∨ b = 10303 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10290
  · exact block_10291
  · exact block_10292
  · exact block_10293
  · exact block_10294
  · exact block_10295
  · exact block_10296
  · exact block_10297
  · exact block_10298
  · exact block_10299
  · exact block_10300
  · exact block_10301
  · exact block_10302
  · exact block_10303

end BFAsymptotic.ExactNode.CachedNode22
