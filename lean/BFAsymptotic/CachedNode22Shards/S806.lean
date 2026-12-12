import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_11284 : block 11284 = true := by decide +kernel
private theorem block_11285 : block 11285 = true := by decide +kernel
private theorem block_11286 : block 11286 = true := by decide +kernel
private theorem block_11287 : block 11287 = true := by decide +kernel
private theorem block_11288 : block 11288 = true := by decide +kernel
private theorem block_11289 : block 11289 = true := by decide +kernel
private theorem block_11290 : block 11290 = true := by decide +kernel
private theorem block_11291 : block 11291 = true := by decide +kernel
private theorem block_11292 : block 11292 = true := by decide +kernel
private theorem block_11293 : block 11293 = true := by decide +kernel
private theorem block_11294 : block 11294 = true := by decide +kernel
private theorem block_11295 : block 11295 = true := by decide +kernel
private theorem block_11296 : block 11296 = true := by decide +kernel
private theorem block_11297 : block 11297 = true := by decide +kernel

theorem checked_S806 (b : ℕ) (hl : 11284 ≤ b) (hh : b < 11298) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 11284 ∨ b = 11285 ∨ b = 11286 ∨ b = 11287 ∨ b = 11288 ∨ b = 11289 ∨ b = 11290 ∨ b = 11291 ∨ b = 11292 ∨ b = 11293 ∨ b = 11294 ∨ b = 11295 ∨ b = 11296 ∨ b = 11297 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_11284
  · exact block_11285
  · exact block_11286
  · exact block_11287
  · exact block_11288
  · exact block_11289
  · exact block_11290
  · exact block_11291
  · exact block_11292
  · exact block_11293
  · exact block_11294
  · exact block_11295
  · exact block_11296
  · exact block_11297

end BFAsymptotic.ExactNode.CachedNode22
