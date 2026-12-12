import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_11326 : block 11326 = true := by decide +kernel
private theorem block_11327 : block 11327 = true := by decide +kernel
private theorem block_11328 : block 11328 = true := by decide +kernel
private theorem block_11329 : block 11329 = true := by decide +kernel
private theorem block_11330 : block 11330 = true := by decide +kernel
private theorem block_11331 : block 11331 = true := by decide +kernel
private theorem block_11332 : block 11332 = true := by decide +kernel
private theorem block_11333 : block 11333 = true := by decide +kernel
private theorem block_11334 : block 11334 = true := by decide +kernel
private theorem block_11335 : block 11335 = true := by decide +kernel
private theorem block_11336 : block 11336 = true := by decide +kernel
private theorem block_11337 : block 11337 = true := by decide +kernel
private theorem block_11338 : block 11338 = true := by decide +kernel
private theorem block_11339 : block 11339 = true := by decide +kernel

theorem checked_S809 (b : ℕ) (hl : 11326 ≤ b) (hh : b < 11340) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 11326 ∨ b = 11327 ∨ b = 11328 ∨ b = 11329 ∨ b = 11330 ∨ b = 11331 ∨ b = 11332 ∨ b = 11333 ∨ b = 11334 ∨ b = 11335 ∨ b = 11336 ∨ b = 11337 ∨ b = 11338 ∨ b = 11339 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_11326
  · exact block_11327
  · exact block_11328
  · exact block_11329
  · exact block_11330
  · exact block_11331
  · exact block_11332
  · exact block_11333
  · exact block_11334
  · exact block_11335
  · exact block_11336
  · exact block_11337
  · exact block_11338
  · exact block_11339

end BFAsymptotic.ExactNode.CachedNode22
