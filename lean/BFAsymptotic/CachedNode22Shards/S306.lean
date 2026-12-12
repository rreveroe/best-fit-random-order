import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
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
private theorem block_4293 : block 4293 = true := by decide +kernel
private theorem block_4294 : block 4294 = true := by decide +kernel
private theorem block_4295 : block 4295 = true := by decide +kernel
private theorem block_4296 : block 4296 = true := by decide +kernel
private theorem block_4297 : block 4297 = true := by decide +kernel

theorem checked_S306 (b : ℕ) (hl : 4284 ≤ b) (hh : b < 4298) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4284 ∨ b = 4285 ∨ b = 4286 ∨ b = 4287 ∨ b = 4288 ∨ b = 4289 ∨ b = 4290 ∨ b = 4291 ∨ b = 4292 ∨ b = 4293 ∨ b = 4294 ∨ b = 4295 ∨ b = 4296 ∨ b = 4297 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4284
  · exact block_4285
  · exact block_4286
  · exact block_4287
  · exact block_4288
  · exact block_4289
  · exact block_4290
  · exact block_4291
  · exact block_4292
  · exact block_4293
  · exact block_4294
  · exact block_4295
  · exact block_4296
  · exact block_4297

end BFAsymptotic.ExactNode.CachedNode22
