import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5292 : block 5292 = true := by decide +kernel
private theorem block_5293 : block 5293 = true := by decide +kernel
private theorem block_5294 : block 5294 = true := by decide +kernel
private theorem block_5295 : block 5295 = true := by decide +kernel
private theorem block_5296 : block 5296 = true := by decide +kernel
private theorem block_5297 : block 5297 = true := by decide +kernel
private theorem block_5298 : block 5298 = true := by decide +kernel
private theorem block_5299 : block 5299 = true := by decide +kernel
private theorem block_5300 : block 5300 = true := by decide +kernel
private theorem block_5301 : block 5301 = true := by decide +kernel
private theorem block_5302 : block 5302 = true := by decide +kernel
private theorem block_5303 : block 5303 = true := by decide +kernel
private theorem block_5304 : block 5304 = true := by decide +kernel
private theorem block_5305 : block 5305 = true := by decide +kernel

theorem checked_S378 (b : ℕ) (hl : 5292 ≤ b) (hh : b < 5306) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5292 ∨ b = 5293 ∨ b = 5294 ∨ b = 5295 ∨ b = 5296 ∨ b = 5297 ∨ b = 5298 ∨ b = 5299 ∨ b = 5300 ∨ b = 5301 ∨ b = 5302 ∨ b = 5303 ∨ b = 5304 ∨ b = 5305 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5292
  · exact block_5293
  · exact block_5294
  · exact block_5295
  · exact block_5296
  · exact block_5297
  · exact block_5298
  · exact block_5299
  · exact block_5300
  · exact block_5301
  · exact block_5302
  · exact block_5303
  · exact block_5304
  · exact block_5305

end BFAsymptotic.ExactNode.CachedNode22
